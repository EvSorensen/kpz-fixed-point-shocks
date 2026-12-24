# Invariant measures and shocks in the KPZ fixed point

Lean 4 formalization of the main results of [Dunlap and Sorensen, arXiv:2508.15598v3](https://arxiv.org/abs/2508.15598v3). The [proof guide](PROGRESS.md) maps the statements to Lean and describes where the arguments differ from the paper.

* [Theorem 1.1](Shocks/Theorem11.lean) proves invariance of the Brownian and radial profile viewed from a shock.
* [Theorem 1.2](Shocks/Theorem12.lean) gives the uniform limit for the location of the minimum and the limit of the full recentered profile.
* [Theorem 1.3](Shocks/Theorem13.lean) classifies the extremal invariant laws.
* Theorem 1.4 treats fluctuations for [Brownian and radial data](Shocks/RadialCLT.lean), [a deterministic wedge](Shocks/Theorem14ii.lean), and [jointly invariant data](Shocks/NuFluctuations.lean).

## Theorem 1.4(ii) with the flat KPZ law

Let $H$ be the KPZ fixed point at time one and spatial position zero, started from the constant zero profile. For $\theta>0$, let $I_t^-$ and $I_t^+$ be the interfaces from the cut at zero in the profile $2\theta |x|$. For independent copies $H_1,H_2$ of $H$, [`theorem_1_4_ii`](Shocks/Theorem14ii.lean) proves

$$
\frac{I_t^+-I_t^-}{t^{1/3}} \xrightarrow{\mathbb P} 0,
\qquad
\frac{I_t^\pm}{t^{1/3}} \xrightarrow{\mathrm d} \frac{H_1-H_2}{4\theta}.
$$

The second limit holds for each endpoint. Lean defines the two heights on the product of their common law and proves that this marginal agrees with the variational KPZ evolution. The paper's further identification of $2^{2/3}H$ with the Tracy–Widom GOE law is outside the scope of this verification.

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
