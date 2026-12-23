# Invariant measures and shocks in the KPZ fixed point

Lean 4 project for [Dunlap and Sorensen, arXiv:2508.15598v3](https://arxiv.org/abs/2508.15598v3).
Lean verifies [Theorem 1.3](Shocks/Theorem13.lean) on extremal invariant laws and [Theorem 1.4(iii)](Shocks/NuFluctuations.lean) on fluctuations for jointly invariant data. The remaining results are in progress. See [the theorem table](PROGRESS.md) for the scope of each proof.

## Build

Use Git with recursive submodules and Lean via elan. For a fresh checkout run

```sh
git clone --recurse-submodules https://github.com/EvSorensen/kpz-fixed-point-shocks.git
cd kpz-fixed-point-shocks
lake exe cache get
lake build
lake env lean Audit.lean
```

The [stationary-horizon](https://github.com/EvSorensen/stationary-horizon/tree/c8e20464581bbff13a1d90b60e3c8cd81d0434d4) submodule pins both the directed landscape and Brownian queue dependencies. Use `git submodule update --init --recursive` to populate an existing checkout.
The project uses the same Lean and Mathlib versions as that submodule.

## Verification

A result counts as complete when its mathematical hypotheses and conclusion match the stated scope, the proof builds, and the transitive axiom audit lists only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or a subset. In particular, conditional reductions are recorded separately from probabilistic inputs.
