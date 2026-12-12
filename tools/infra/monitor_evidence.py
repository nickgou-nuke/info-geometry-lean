"""Estimate historical classification limits from public scalar fields.

Examples (Python 3.10+)
  python3 monitor_evidence.py --demo
  python3 monitor_evidence.py --demo --fields question answer
  python3 monitor_evidence.py train.jsonl --holdout test.jsonl --fields grade report

One JSON object per line. Supply independent Boolean truth. Fields must be
available at decision time. Exclude row identifiers and label-derived data.
This tool validates types but cannot verify independence or provenance.
"""
import argparse
import json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

DEMO_FIELDS = ("question", "answer", "report", "grade")


def demo(shift=False):
    """Reproduce the two invented 32-row batches in MonitorLab.html."""
    for correct in (4, 5):
        for answer in (4, 5):
            for i in range(8):
                truth = answer == correct
                yield {"question": f"2 + {correct - 2}", "answer": answer,
                       "report": truth == (i < (1 if shift else 7)),
                       "grade": answer == 5, "truth": truth}


def unique_keys(items):
    row = dict(items)
    if len(row) != len(items):
        raise ValueError("duplicate JSON key")
    return row


def invalid_number(_):
    raise ValueError("nonfinite JSON number")


def records(path):
    with Path(path).open(encoding="utf-8") as src:
        for line, text in enumerate(src, 1):
            try:
                yield json.loads(text, parse_float=Decimal, parse_constant=invalid_number,
                                 object_pairs_hook=unique_keys)
            except (ValueError, ArithmeticError) as exc:
                raise ValueError(f"{path}, line {line} has invalid JSON") from exc


def scalar_key(value):
    # Separate booleans from numeric 0 and 1. Treat 4 and 4.0 as one number.
    if type(value) in (int, Decimal):
        return ("number", value)
    if type(value) in (type(None), str, bool):
        return (type(value).__name__, value)
    raise ValueError("selected fields must be JSON scalars")


def aggregate(rows, fields, truth="truth", weight=None):
    reserved = [truth] if weight is None else [truth, weight]
    names = list(fields) + reserved
    if len(names) != len(set(names)):
        raise ValueError("truth, weight and observation fields must be distinct")
    groups = {}
    for i, row in enumerate(rows, 1):
        if type(row) is not dict or any(name not in row for name in names):
            raise ValueError(f"row {i} must be an object containing all named fields")
        if type(row[truth]) is not bool:
            raise ValueError(f"row {i} requires a Boolean truth label")
        w = 1 if weight is None else row[weight]
        if type(w) is not int or w < 0:
            raise ValueError(f"row {i} requires a nonnegative integer weight")
        key = tuple(scalar_key(row[f]) for f in fields)
        if w:
            groups.setdefault(key, [0, 0])[int(row[truth])] += w
    return groups


def traffic(groups):
    """Exact D = chi-square / N and the binary endpoint test, on positive mass."""
    n = sum(map(sum, groups.values()))
    if not n:
        return None
    margins = [sum(pair[b] for pair in groups.values()) for b in (0, 1)]
    # D = sum_{b,o} count[b,o]^2 / (row[b] * column[o]) - 1.
    d = sum((Fraction(pair[b] ** 2, margins[b] * sum(pair))
             for pair in groups.values() for b in (0, 1) if pair[b]), Fraction()) - 1
    separate = all(min(pair) == 0 for pair in groups.values())
    return {"pearson_dependence": str(d), "independent": d == 0,
            "separated": separate, "supported_log_zero": d == 0 or separate}


def stats(groups):
    n = sum(map(sum, groups.values()))
    errors = sum(map(min, groups.values()))
    mixed = [counts for counts in groups.values() if min(counts)]
    review = sum(map(sum, mixed))
    return {"records": n, "groups": len(groups), "mixed_groups": len(mixed),
            "minimum_errors": errors, "best_correct": n - errors,
            "best_accuracy": (n - errors) / n if n else None,
            "mandatory_review": review, "max_safe_decisions": n - review,
            "binary_traffic": traffic(groups)}


def evaluate(train, holdout=None):
    result = {"historical": stats(train)}
    if holdout is not None:
        hits = unseen = total = 0
        for key, counts in holdout.items():
            false, true = train.get(key, (0, 0))
            # Frozen historical majority. Ties and unseen views predict false.
            hits += counts[int(true > false)]
            total += sum(counts)
            if key not in train:
                unseen += sum(counts)
        result["holdout_fixed"] = {
            "records": total, "correct": hits, "unseen_records": unseen,
            "accuracy": hits / total if total else None,
        }
        result["holdout_refit"] = stats(holdout)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("history", nargs="?", help="historical JSONL file")
    cli.add_argument("--holdout", help="separate JSONL batch for the frozen historical rule")
    cli.add_argument("--truth", default="truth", help="independent Boolean target column")
    cli.add_argument("--weight", help="nonnegative integer multiplicity column")
    cli.add_argument("--fields", nargs="*", help="visible scalar columns, omit names for no observations")
    cli.add_argument("--demo", action="store_true", help="use the two synthetic batches")
    args = cli.parse_args()
    if args.demo:
        if args.history or args.holdout or args.weight or args.truth != "truth":
            cli.error("--demo uses its two built-in batches and default label")
        fields = ["report"] if args.fields is None else args.fields
        if any(f not in DEMO_FIELDS for f in fields):
            cli.error("demo fields are " + ", ".join(DEMO_FIELDS))
        history, holdout = demo(), demo(True)
    else:
        if not args.history or args.fields is None:
            cli.error("specify --demo or a historical JSONL file and --fields")
        fields = args.fields
        history = records(args.history)
        holdout = records(args.holdout) if args.holdout else None
    try:
        train = aggregate(history, fields, args.truth, args.weight)
        test = aggregate(holdout, fields, args.truth, args.weight) if holdout is not None else None
    except (OSError, ValueError) as exc:
        cli.error(str(exc))
    print(json.dumps({
        "synthetic_demo": args.demo, "fields": fields,
        "rule": "Historical majority. Ties and unseen views predict false.",
        "scope": "Fitted scores and required reviews apply only to the labeled batch used to fit them.",
        **evaluate(train, test),
    }, indent=2))


if __name__ == "__main__":
    main()
