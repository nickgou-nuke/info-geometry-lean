# Agent message reviews

Status: `review-only` historical evidence. This directory is not SOP or proof
authority.

These packets summarize what agents submitted to model/oracle/collaborator
lanes and what came back. They were produced by
`tools/infra/gepa_agent_message_observer.py` and previously lived under
`quarantine/agent_message_reviews/`.

## Inventory

| Review | SHA-256 | Observations | Fitness |
|---|---|---:|---:|
| [`20260607T053037Z_message_review.md`](20260607T053037Z_message_review.md) | `f084c7955000be8010e5a900a1e509e4f65291f355ec33dd86394a4d15bb0596` | 83 | 1.0 |
| [`20260808T172052Z_message_review.md`](20260808T172052Z_message_review.md) | `08108403a4f7477ba52ccaff17600a232911154f5c29100cc1a16ef32c8fd176` | 488,912 | 0.00713 |

The observation and report artifacts referenced inside each review are local
run evidence under `artifacts/gepa_agent_message_observer/`. They are not
tracked source.

## What the reviews establish

- The first packet is mostly unscored legacy traffic: 82 of 83 observations
  carry `unscored_legacy_prompt`.
- The second packet records a large lane with very low measured success:
  486,014 `unknown_message_outcome` observations, 358
  `exception_before_send`, and 137 `Hermes timeout after 90s` observations.
- The proposed mutations in both packets are explicitly `proposal_only`.

## Promotion boundary

Reading these packets does not promote a prompt, workflow, skill, or SOP. Any
stable change requires a separate reviewed commit with its own validation.
The observer's empirical metrics describe message outcomes, not theorem
correctness.

## Provenance

Copied from `quarantine/agent_message_reviews/` on 2026-12-04 after verifying
the SHA-256 digests above. The source files were removed after a tar backup in
`~/.trash-auto/`.
