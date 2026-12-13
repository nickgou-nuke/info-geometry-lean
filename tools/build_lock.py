#!/usr/bin/env python3
from __future__ import annotations

import fcntl
import hashlib
import json
import os
import time
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Any, TextIO
from uuid import uuid4


_CHECKOUT_ID = hashlib.sha256(
    str(Path(__file__).resolve().parents[1]).encode("utf-8")
).hexdigest()[:12]
DEFAULT_BUILD_LOCK_PATH = Path(
    os.environ.get(
        "INFO_GEOMETRY_BUILD_LOCK",
        f"/tmp/info-geometry-build-{_CHECKOUT_ID}.lock",
    )
)
_QUEUE_POLL_SECONDS = 0.1


class BuildLockBusyError(RuntimeError):
    def __init__(self, lock_path: Path, metadata: dict[str, Any] | None = None) -> None:
        self.lock_path = lock_path
        self.metadata = metadata or {}
        owner = self.metadata.get("owner")
        pid = self.metadata.get("pid")
        details = []
        if owner:
            details.append(f"owner={owner}")
        if pid:
            details.append(f"pid={pid}")
        suffix = f" ({', '.join(details)})" if details else ""
        super().__init__(f"build lock busy: {lock_path}{suffix}")


def read_lock_metadata(lock_path: Path) -> dict[str, Any] | None:
    try:
        raw = lock_path.read_text(encoding="utf-8").strip()
    except FileNotFoundError:
        return None
    except OSError:
        return None
    if not raw:
        return None
    try:
        data = json.loads(raw)
    except json.JSONDecodeError:
        return {"raw": raw}
    return data if isinstance(data, dict) else {"raw": data}


@contextmanager
def _queue_guard(lock_path: Path) -> Iterator[Path]:
    queue = lock_path.with_name(f"{lock_path.name}.queue")
    queue.mkdir(parents=True, exist_ok=True)
    with (queue / "guard").open("a", encoding="utf-8") as guard:
        fcntl.flock(guard.fileno(), fcntl.LOCK_EX)
        yield queue


def _live_tickets(queue: Path) -> Iterator[Path]:
    """Prune dead waiters by their leases, including across PID namespaces."""
    for ticket in sorted(queue.glob("*.ticket")):
        with ticket.open("r+", encoding="utf-8") as lease:
            try:
                fcntl.flock(lease.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                pass
            else:
                ticket.unlink()
                continue
        yield ticket


def read_build_queue(lock_path: Path = DEFAULT_BUILD_LOCK_PATH) -> dict[str, Any]:
    """Return the recorded exclusive owner and live waiters in admission order."""
    with _queue_guard(lock_path) as queue:
        return {
            "lock_path": str(lock_path),
            "exclusive_owner": read_lock_metadata(lock_path),
            "waiting": [read_lock_metadata(ticket) for ticket in _live_tickets(queue)],
        }


class BuildLock:
    def __init__(
        self, lock_path: Path, owner: str, *, block: bool = True, shared: bool = False
    ) -> None:
        self.lock_path = lock_path
        self.owner = owner
        self.block = block
        self.shared = shared
        self._handle: Any = None
        self._ref_count: int = 0

    def _acquire_in_order(self, handle: TextIO, flags: int) -> None:
        ticket: Path | None = None
        lease: TextIO | None = None
        flags |= fcntl.LOCK_NB
        try:
            with _queue_guard(self.lock_path) as queue:
                if next(_live_tickets(queue), None) is None:
                    try:
                        fcntl.flock(handle.fileno(), flags)
                    except BlockingIOError:
                        if not self.block:
                            raise
                    else:
                        return
                elif not self.block:
                    raise BuildLockBusyError(self.lock_path, read_lock_metadata(self.lock_path))

                last = max(queue.glob("*.ticket"), default=None)
                sequence = 0 if last is None else int(last.stem.partition("-")[0]) + 1
                ticket = queue / f"{sequence:020}-{uuid4().hex}.ticket"
                lease = ticket.open("x", encoding="utf-8")
                fcntl.flock(lease.fileno(), fcntl.LOCK_EX)
                json.dump({
                    "owner": self.owner,
                    "pid": os.getpid(),
                    "mode": "shared" if self.shared else "exclusive",
                    "enqueuedAt": time.time(),
                }, lease, ensure_ascii=False)
                lease.flush()

            while True:
                with _queue_guard(self.lock_path) as queue:
                    if next(_live_tickets(queue), None) == ticket:
                        try:
                            fcntl.flock(handle.fileno(), flags)
                        except BlockingIOError:
                            pass
                        else:
                            return
                time.sleep(_QUEUE_POLL_SECONDS)
        finally:
            if lease is not None and ticket is not None:
                with _queue_guard(self.lock_path):
                    lease.close()
                    ticket.unlink(missing_ok=True)

    def acquire(self) -> "BuildLock":
        if self._handle is not None:
            self._ref_count += 1
            return self
        self.lock_path.parent.mkdir(parents=True, exist_ok=True)
        handle = self.lock_path.open("a+", encoding="utf-8")
        flags = fcntl.LOCK_SH if self.shared else fcntl.LOCK_EX
        try:
            self._acquire_in_order(handle, flags)
        except BlockingIOError as exc:
            meta = read_lock_metadata(self.lock_path) or {}
            handle.close()
            raise BuildLockBusyError(self.lock_path, meta) from exc
        except BaseException:
            handle.close()
            raise

        if not self.shared:
            try:
                handle.seek(0)
                handle.truncate(0)
                handle.write(
                    json.dumps(
                        {
                            "owner": self.owner,
                            "pid": os.getpid(),
                            "acquiredAt": time.time(),
                        },
                        ensure_ascii=False,
                    )
                    + "\n"
                )
                handle.flush()
            except BaseException:
                try:
                    fcntl.flock(handle.fileno(), fcntl.LOCK_UN)
                finally:
                    handle.close()
                raise
        self._handle = handle
        self._ref_count = 1
        return self

    def release(self) -> None:
        if self._handle is None:
            return
        if self._ref_count > 1:
            self._ref_count -= 1
            return
        self._ref_count = 0
        handle = self._handle
        self._handle = None
        try:
            if not self.shared:
                handle.seek(0)
                handle.truncate(0)
                handle.flush()
            fcntl.flock(handle.fileno(), fcntl.LOCK_UN)
        finally:
            handle.close()

    def fileno(self) -> int:
        """Descriptor to inherit into a child that must retain this lock."""
        if self._handle is None:
            raise RuntimeError("build lock is not acquired")
        return self._handle.fileno()

    def __enter__(self) -> "BuildLock":
        return self.acquire()

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.release()


def acquire_build_lock(
    lock_path: Path | None, owner: str, *, block: bool = True, shared: bool = False
) -> BuildLock:
    return BuildLock(
        lock_path or DEFAULT_BUILD_LOCK_PATH, owner, block=block, shared=shared
    ).acquire()
