# Invariant measures and shocks in the KPZ fixed point

This Lean 4 project formalizes the main results of Alexander Dunlap and Evan Sorensen, [*Invariant measures and shocks in the KPZ fixed point*](https://doi.org/10.1214/26-EJP1562), *Electronic Journal of Probability* **31** (2026), paper no. 111, 1–61. The [proof guide](PROGRESS.md) follows the numbering in [arXiv:2508.15598v3](https://arxiv.org/abs/2508.15598v3) and explains the scope of each proof.

* [Theorem 1.1](Shocks/Theorem11.lean) proves invariance of the Brownian and radial profile viewed from a shock.
* [Theorem 1.2](Shocks/Theorem12.lean) gives the uniform limit for the location of the minimum and the limit of the full recentered profile.
* [Theorem 1.3](Shocks/Theorem13.lean) classifies the extremal invariant laws.
* Theorem 1.4 treats fluctuations for [Brownian and radial data](Shocks/RadialCLT.lean), [a deterministic wedge](Shocks/Theorem14ii.lean), and [jointly invariant data](Shocks/NuFluctuations.lean).

## Theorem 1.4(ii) with the flat KPZ law

**Statement in the paper.** For $\theta>0$ and initial data $f(x)=2\theta |x|$, let $b_t^-$ and $b_t^+$ denote the left and right interfaces from the cut at zero. Dunlap and Sorensen state Theorem 1.4(ii) in terms of the difference of two independent Tracy–Widom GOE random variables $X_1$ and $X_2$. As $t\to\infty$,

$$
\frac{b_t^+-b_t^-}{t^{1/3}} \xrightarrow{\mathrm d} 0,
\qquad
\frac{b_t^+}{t^{1/3}} \xrightarrow{\mathrm d} \frac{X_1-X_2}{2^{8/3}\theta}.
$$

**Identification of the flat KPZ law.** Let $H$ be the height of the KPZ fixed point at time one and position zero, started from the constant zero profile. The variational formula gives $H \overset{\mathrm d}{=} \sup_{x\in\mathbb R}(\mathcal A_2(x)-x^2)$, where $\mathcal A_2$ is the Airy₂ process. Thus $2^{2/3}H$ has the Tracy–Widom GOE distribution.

Johansson proved the Airy₂ maximum identity in [*Discrete polynuclear growth and determinantal processes*](https://arxiv.org/abs/math/0206208), Corollary 1.3. Corwin, Quastel and Remenik give a direct proof with the corrected scaling in [*Continuum statistics of the Airy₂ process*](https://doi.org/10.1007/s00220-012-1582-0), *Communications in Mathematical Physics* **317** (2013), 347–362, [Theorem 1 and Section 2](https://arxiv.org/pdf/1106.2717).

**What Lean proves.** For independent copies $H_1,H_2$ of the flat KPZ height $H$, [`theorem_1_4_ii`](Shocks/Theorem14ii.lean) proves

$$
\frac{b_t^+-b_t^-}{t^{1/3}} \xrightarrow{\mathbb P} 0,
\qquad
\frac{b_t^\pm}{t^{1/3}} \xrightarrow{\mathrm d} \frac{H_1-H_2}{4\theta}.
$$

The position limit holds for each endpoint. Substituting $X_i=2^{2/3}H_i$ gives the paper’s normalization. **The Lean formalization stops at the difference of independent flat KPZ heights. It does not include the identification with the Tracy–Widom GOE distribution.**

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
