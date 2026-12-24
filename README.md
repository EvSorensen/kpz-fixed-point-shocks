# Invariant measures and shocks in the KPZ fixed point

This Lean 4 project formalizes the main results of Alexander Dunlap and Evan Sorensen, [*Invariant measures and shocks in the KPZ fixed point*](https://doi.org/10.1214/26-EJP1562), *Electronic Journal of Probability* **31** (2026), paper no. 111, 1–61. The [proof guide](PROGRESS.md) follows the numbering in [arXiv:2508.15598v3](https://arxiv.org/abs/2508.15598v3) and explains the scope of each proof.

Evan Sorensen, Assistant Professor of Mathematics at Indiana University, directed this Lean formalization.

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

## Acknowledgment

Evan Sorensen benefited from access to a GPT Pro 200 seat provided by Amol Aggarwal as part of OpenAI’s support for researchers affiliated with the Simons Foundation, and in particular in relation to the Targeted Simons Research Group on Universality of Integrable Systems.

## Lean code sources

The proofs in [`Shocks/`](Shocks) build on the following Lean projects. The links point to the revisions used here.

| Source | Use in this project |
| --- | --- |
| [EvSorensen/stationary-horizon](https://github.com/EvSorensen/stationary-horizon/tree/c8e20464581bbff13a1d90b60e3c8cd81d0434d4) | Construction of the stationary horizon, joint invariance, attraction to Brownian laws, and comparison of maximizing paths. |
| [Christopher Janjigian’s KPZ](https://github.com/cjanjigi/KPZ/tree/a53033792dac607210b2eeed332135701c603dbc) | The stationary-horizon project uses [positive-temperature queue results](https://github.com/cjanjigi/KPZ/blob/a53033792dac607210b2eeed332135701c603dbc/KPZHorizon/Inputs/BurkeCut.lean) to prove the [Brownian Burke property](https://github.com/EvSorensen/stationary-horizon/blob/c8e20464581bbff13a1d90b60e3c8cd81d0434d4/StationaryHorizon/Burke.lean). |
| [DirectedLandscapeDOV](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV) in Scott Armstrong and Christopher Janjigian’s KPZ-directed-landscape | Janjigian’s formalization of Dauvergne, Ortmann and Virág supplies the directed landscape and Airy sheet laws. We also use its Airy line ensemble results and [weak convergence criterion](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV/PathLaws/Convergence/FiniteLowerRectangleWeakLimit.lean). |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) | Measure theory, probability, analysis, topology, and proof tactics. |

The [stationary-horizon Lake configuration](https://github.com/EvSorensen/stationary-horizon/blob/c8e20464581bbff13a1d90b60e3c8cd81d0434d4/Upstream/lakefile.lean) combines the two KPZ libraries. The [Lake manifest](lake-manifest.json) records the Mathlib revision and its dependencies.

### Adapted arguments and definitions

* [`IntegerDirection.lean`](Shocks/IntegerDirection.lean) adapts [`RayEvent.direction_exists`](https://github.com/EvSorensen/stationary-horizon/blob/c8e20464581bbff13a1d90b60e3c8cd81d0434d4/StationaryHorizon/EveryRay.lean#L15) to paths observed at integer times.
* [`SectionMixing.lean`](Shocks/SectionMixing.lean) adapts the [two-block argument in `AiryActualTopRowLaw.lean`](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV/PathLaws/LastPassage/AiryActualTopRowLaw.lean#L360) to prove mixing of the Airy top row.
* [`ExtendedAiry.lean`](Shocks/ExtendedAiry.lean) uses the [Gaussian complement identity](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV/PathLaws/LastPassage/AiryKernelGaussianComplement.lean) adapted from Yuchen Liao’s work. Our kernel formula follows [`KPZ.AiryTwo.extended` in ballistic-kpz-lean](https://github.com/jsmorph/ballistic-kpz-lean/blob/eccd6f8729f16c61faf1e19ca3ec20140c895e07/KPZ/AiryTwo/Defs.lean), which credits [Scott Armstrong’s implementation](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/KPZFixedPoint/SingleWedge/OffSite.lean). We used ballistic-kpz-lean as a reference for the formula. The build does not import that project or its GOE proof.

## Build

Use Git with recursive submodules and Lean via elan. For a fresh checkout run

```sh
git clone --recurse-submodules https://github.com/EvSorensen/kpz-fixed-point-shocks.git
cd kpz-fixed-point-shocks
lake exe cache get
lake build
lake env lean Audit.lean
```

Use `git submodule update --init --recursive` to populate an existing checkout.
The project uses the same Lean and Mathlib versions as that submodule.

## Verification

A result counts as complete when its mathematical hypotheses and conclusion match the stated scope, the proof builds, and the transitive axiom audit lists only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or a subset. In particular, conditional reductions are recorded separately from probabilistic inputs.
