import argparse
import os
import sys
from pathlib import Path

sys.path.insert(0, os.path.abspath("."))
sys.path.insert(0, os.path.abspath("./src"))

from igf.graph.decl_schema import STRUCTURAL_FINGERPRINT_VERSION, TERM_DIGEST_VERSION
from tools.infra.arango_env import (
    arango_database,
    arango_endpoint,
    arango_password,
    arango_username,
    load_repo_arango_env,
)
from tools.infra.decl_graph_generation import resolve_decl_graph_generation


def build_sorry_equivalents_query() -> str:
    """Return generation-pinned AQL grouping closed declarations by full fingerprint tuple."""
    return """
    FOR d IN @@decls
      LET hasModern = (d.typeDigest != null OR d.valueDigest != null)
      LET closedDigests = (
        d.typeDigest != null AND d.valueDigest != null
        AND d.typeDigest.algorithmVersion == @termAlg
        AND d.valueDigest.algorithmVersion == @termAlg
        AND d.typeDigest.openTerm == false
        AND d.valueDigest.openTerm == false
      )
      LET legacyPair = !hasModern
          AND d.typeFingerprint.algorithmVersion == @structuralAlg
          AND d.valueFingerprint.algorithmVersion == @structuralAlg
      FILTER closedDigests OR legacyPair
      LET alg = closedDigests ? @termAlg : @structuralAlg
      LET typeFp = closedDigests ? d.typeDigest.digest : d.canonicalTypeHash
      LET valueFp = closedDigests ? d.valueDigest.digest : d.canonicalValueHash
      FILTER IS_STRING(typeFp) AND typeFp != ""
      FILTER IS_STRING(valueFp) AND valueFp != ""
      LET name_lower = LOWER(d.name)
      FILTER name_lower LIKE "%sorry%"
          OR name_lower LIKE "%_true%"
          OR name_lower LIKE "%trivial%"
      COLLECT algorithmVersion = alg, typeFingerprint = typeFp,
              valueFingerprint = valueFp INTO targets
      FILTER LENGTH(targets) > 1
      RETURN {
        algorithmVersion,
        typeFingerprint,
        valueFingerprint,
        canonicalValueHash: valueFingerprint,
        targetDeclarations: SORTED(targets[*].d.name),
        matchingDeclarations: (
          FOR peer IN @@decls
            LET peerHasModern = (peer.typeDigest != null OR peer.valueDigest != null)
            LET peerClosedDigests = (
              peer.typeDigest != null AND peer.valueDigest != null
              AND peer.typeDigest.algorithmVersion == @termAlg
              AND peer.valueDigest.algorithmVersion == @termAlg
              AND peer.typeDigest.openTerm == false
              AND peer.valueDigest.openTerm == false
            )
            LET peerLegacyPair = !peerHasModern
                AND peer.typeFingerprint.algorithmVersion == @structuralAlg
                AND peer.valueFingerprint.algorithmVersion == @structuralAlg
            FILTER peerClosedDigests OR peerLegacyPair
            LET peerAlg = peerClosedDigests ? @termAlg : @structuralAlg
            LET peerTypeFp = peerClosedDigests ? peer.typeDigest.digest : peer.canonicalTypeHash
            LET peerValueFp = peerClosedDigests ? peer.valueDigest.digest : peer.canonicalValueHash
            FILTER peerAlg == algorithmVersion
            FILTER peerTypeFp == typeFingerprint
            FILTER peerValueFp == valueFingerprint
            RETURN peer.name
        )
      }
    """


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Query generation-pinned matching-fingerprint review candidates."
    )
    parser.add_argument(
        "--generation-id",
        required=True,
        help="Complete decl_graph_generations ID to query.",
    )
    parser.add_argument(
        "--output",
        default="astaqlhash_sorry_equivalents_report.md",
        help="Markdown report output path.",
    )
    args = parser.parse_args(argv)

    from arango import ArangoClient

    load_repo_arango_env(Path(".").resolve())
    client = ArangoClient(hosts=arango_endpoint())
    db = client.db(arango_database(), username=arango_username(), password=arango_password())
    receipt = resolve_decl_graph_generation(db, args.generation_id)
    gen_id = receipt.get("_key") or args.generation_id
    decl_collection = receipt["declCollection"]
    build_fingerprint = receipt["buildFingerprint"]

    print(
        f"=== ASTAQLHASH Matching-Value-Fingerprint Candidates "
        f"(generation={gen_id}, decls={decl_collection}) ==="
    )

    results = list(
        db.aql.execute(
            build_sorry_equivalents_query(),
            bind_vars={
                "@decls": decl_collection,
                "termAlg": TERM_DIGEST_VERSION,
                "structuralAlg": STRUCTURAL_FINGERPRINT_VERSION,
            },
        )
    )

    report_path = Path(args.output)
    with open(report_path, "w") as f:
        f.write("# ASTAQLHASH Value-Fingerprint Candidate Report\n\n")
        f.write(
            f"Generation: `{gen_id}` (`{decl_collection}`, "
            f"buildFingerprint=`{build_fingerprint}`)\n\n"
        )
        f.write(
            "This report groups closed (`openTerm == false`) declarations with matching "
            "`(algorithmVersion, typeFingerprint, valueFingerprint)` tuples. A fingerprint match is "
            "a navigation candidate only; it does not establish structural identity, theorem "
            "equivalence, or shared proof debt.\n\n"
        )

        f.write("## Matching Value-Fingerprint Candidates\n\n")
        for row in results:
            hash_val = row.get("canonicalValueHash")
            f.write(f"### Candidate Shape Hash: `{hash_val}`\n\n")
            f.write("Target declarations:\n")
            for decl in row["targetDeclarations"]:
                f.write(f"- `{decl}`\n")
            f.write("\nAll closed declarations sharing this full fingerprint tuple (source review required):\n")
            for decl in row["matchingDeclarations"]:
                f.write(f"- `{decl}`\n")
            f.write("\n---\n\n")

    print(f"Report successfully generated at: {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
