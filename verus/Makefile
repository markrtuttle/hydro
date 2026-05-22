VERUS := /Users/mrtuttle/tools/verus/verus
WORKSPACE_ROOT := $(shell cd .. && pwd)
EXTRACTOR := cargo run --manifest-path extractor/Cargo.toml
INPUT := ../hydro_std/src/quorum.rs
OUTPUT := extractor/output/quorum_extracted.rs
PROOF_ABSTRACT := proof/abstract_proof.rs
PROOF_DETERMINISM := proof/sliced_determinism.rs
PROOF_EXEC := proof/quorum_exec.rs

.PHONY: all build extract verify gap clean

all: build extract verify gap

## Build the extractor tool
build:
	@echo "=== Building sliced_extractor ==="
	cargo build --manifest-path extractor/Cargo.toml
	@echo

## Run the extractor on quorum.rs to produce lambda-lifted output
extract: build
	@echo "=== Extracting sliced! bodies from $(INPUT) ==="
	$(EXTRACTOR) -- $(INPUT) $(OUTPUT)
	@echo "Output written to $(OUTPUT)"
	@echo

## Run Verus on all proof files
verify:
	@echo "=== Verifying abstract determinism proof ==="
	cd proof && $(VERUS) abstract_proof.rs
	@echo
	@echo "=== Verifying quorum determinism proof ==="
	cd proof && $(VERUS) sliced_determinism.rs
	@echo
	@echo "=== Verifying exec bridge ==="
	cd proof && $(VERUS) quorum_exec.rs
	@echo

## Show the trust gap: compare what the code does vs what the proof reasons about
gap: extract
	@echo "================================================================"
	@echo "TRUST GAP ANALYSIS"
	@echo "================================================================"
	@echo
	@echo "The proof verifies a hand-written Verus model (quorum_step)."
	@echo "The extractor produces a lambda-lifted view of the actual code."
	@echo "The trust gap is: are these two descriptions of the same logic?"
	@echo
	@echo "Below are the two sides for comparison."
	@echo
	@echo "----------------------------------------------------------------"
	@echo "LEFT SIDE: What the actual code does (extracted from sliced! body)"
	@echo "----------------------------------------------------------------"
	@echo
	@awk '/fn __sliced_tick_body_1/,/\(__body_result, not_all, min_but_not_max\)/' $(OUTPUT)
	@echo
	@echo "----------------------------------------------------------------"
	@echo "RIGHT SIDE: What the proof reasons about (Verus spec)"
	@echo "----------------------------------------------------------------"
	@echo
	@sed -n '/^pub open spec fn quorum_step/,/^}/p' $(PROOF_DETERMINISM)
	@echo
	@echo "----------------------------------------------------------------"
	@echo "CORRESPONDENCE"
	@echo "----------------------------------------------------------------"
	@echo
	@echo "  Extracted code                    Verus model"
	@echo "  ─────────────                     ───────────"
	@echo "  not_all.chain(new_inputs)     <-> state carries success_map, total_map"
	@echo "  .fold(|| (0,0), |accum,val|)  <-> get_or_zero + increment in quorum_step"
	@echo "  .filter(success >= min)       <-> new_sc >= min check"
	@echo "  .filter(total >= max)         <-> new_tc >= max check"
	@echo "  .anti_join(reached_min)       <-> remove from maps when tc >= max"
	@echo "  .filter_not_in(min_but_max)   <-> !st.emitted.contains(r.key)"
	@echo
	@echo "The viewer must judge whether these correspondences are faithful."
	@echo "================================================================"

clean:
	rm -f $(OUTPUT)
