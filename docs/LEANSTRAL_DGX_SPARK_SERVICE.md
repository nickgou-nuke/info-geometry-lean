# Local prover model services (retired)

As of 2026-12-12, this repository no longer ships launch or install instructions
for the Leanstral GGUF or Mistral Small 4 vLLM services. Their repository
launchers and systemd templates have been removed. Qwen 3.8 and Qwen 4 are
managed separately from this repository.

The host still has a root-owned `leanstral-docker.service` that must be stopped,
disabled, and removed with administrator privileges before the final Leanstral
model file can be deleted. Its unit is not versioned in this repository.
