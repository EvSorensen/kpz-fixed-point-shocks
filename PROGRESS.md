# Theorem correspondence

Numbering follows [arXiv v3](https://arxiv.org/pdf/2508.15598v3). The table separates the three regimes of Theorem 1.4.

| Result | Target | Status |
| --- | --- | --- |
| 1.1 and 3.5 | Invariance viewed from a shock | Open |
| 1.2 | Recentered open-system limit | Open |
| 1.3 | Classification of extremal invariant laws | Brownian existence, invariance and extremality proved. The forward direction is reduced to almost-sure existence of finite ordered slopes. |
| 1.4(i) | Shock-frame fluctuations | Open |
| 1.4(ii) | Deterministic initial slopes | Open |
| 1.4(iii) | Jointly invariant fluctuations | Proved for arbitrary initial pairs with law νθ independent of the forward slabs |

## Fixed point profiles and interfaces

| Paper | Lean | Scope |
| --- | --- | --- |
| (1.7), Section 2.2 | [`Admissible`, `CFP`](Shocks/State.lean), [`pack`, `path_injective`, `tendsto_iff_caps`](Shocks/Topology.lean) | The full one-sided growth condition and topology |
| C.1 | [`tendsto_iff_bounds`](Shocks/Topology.lean) | Uniform quadratic upper bounds and compact convergence. The limit's bound follows from its membership. |
| C.6 | [`isClosed_graph`, `polishCFP`](Shocks/State.lean) | Closed embedding by recording the suprema at penalties 1/(n+1) |
| C.2–C.3 | [`compact_cutoff`, `lemma_C_2`, `lemma_C_3`](Shocks/Localization.lean) | Uniform cutoff for compact families of profiles and space-time locations, and a uniform growth bound at fixed times |
| C.4 | [`flow_regular`, `flow_admissible`](Shocks/Evolution.lean) | Fixed initial and final times on a regular landscape, including existence of maximizers |
| C.5 | [`continuous_evolveProfile`](Shocks/Evolution.lean) | Continuity in the full profile topology at fixed times |
| (2.8)–(2.9) | [`recenter`, `leftShock`, `rightShock`, `Crossing.interval`](Shocks/Interfaces.lean) | The whole zero interval, including ties |
| (2.11) | [`flow_max`](Shocks/Interfaces.lean) | Variational evolution commutes with the pointwise maximum |
| (2.1)–(2.4) | [`V`, `Y`, `X` and pinned variants](Shocks/Slopes.lean) | Set definitions. See [Borel.lean](Shocks/Borel.lean) for coordinate measurability and the Borel proofs for all six sets. |
| A.3–A.4 | [`Slopes.toUC`, `Slopes.flow`, `preserve_X`](Shocks/Slopes.lean) | Transfer from the stationary-horizon estimates for paths with finite slopes |
| 2.7(i) | [`transition_comp`](Shocks/Transition.lean), [`independent_record`](Shocks/PastIndependence.lean) | [`proposition_2_7_i`](Shocks/Markov.lean) gives the joint law of the history on [s,r] and the state at t > r by sampling an independent sheet of duration t−r. |
| 2.7(ii) | [`measurable_evolution`, `continuous_project`, `proposition_2_7_ii`](Shocks/Feller.lean) | Feller continuity for finite vectors, all nonnegative times and continuous vertical centering |
| 2.3 | [`interfaces`](Shocks/Interfaces.lean) | Both half-line comparisons given crossing and attainment |
| 2.3 | [`proposition_2_3`](Shocks/Slopes.lean) | Both endpoints from membership in X(θ) for θ > 0, strict times and a continuous landscape slice with the global parabolic bound and quadrangle inequality |
| 5.1 | [`envelope_bdd`, `endpoints_aemeasurable`](Shocks/Envelope.lean), [`zero_error`, `width_error`](Shocks/Transfer.lean), [`root_approx`, `lemma_5_1`](Shocks/Fluctuations.lean) | Both endpoints converge in distribution and the rescaled width vanishes in probability. |
| 2.3 + 5.1 | [`difference_properties`, `interface_limit`](Shocks/Fluctuations.lean) | The transfer applies to the competition interfaces given coordinate measurability, the height limit and the envelope estimate. |
| 5.4 | [`stationary_envelope`](Shocks/StationaryEnvelope.lean), [`centered_gap_law`, `initialGap_error`](Shocks/HorizonGap.lean), [`lemma_5_4`](Shocks/Joint.lean) | A horizon realization with the landscape and horizon laws, càdlàg paths and independence from the forward slabs as in 2.10. |
| (4.7) | [`queue_past_congr`, `opposite_sides`, `equation_4_7`](Shocks/Characteristics.lean) | Exact centered Gaussian law at every positive time with variance 4θ |
| 4.6 | [`unitInput_law`, `unitSheet_law`, `shifted_height_law`](Shocks/ShiftedHeight.lean), [`clt_from_marginals`, `proposition_4_6`](Shocks/HeightCLT.lean) | Height difference on the square-root time scale for horizon initial data |
| 1.4(iii) | [`horizon_mem_X`, `joint_properties`, `theorem_1_4_iii`](Shocks/JointFluctuations.lean) | Both Gaussian limits and convergence in probability of the scaled width for a stationary horizon independent of the forward slabs |
| 2.9, 4.6, 1.4(iii) | [`observe_eq`](Shocks/PairObservation.lean), [`nu`, `observation_law`, `nu_fluctuations`](Shocks/NuFluctuations.lean) | Any pair with law νθ independent of the forward slabs. No coupling to a full horizon is required. |
| 2.6, 4.7 | [`continuous_joinProfiles`, `lemma_2_6`, `lemma_4_7`, `splitV_evolution`](Shocks/Split.lean) | Continuous right inverse of the pointwise maximum and its evolution |
| 4.8 | [`tight_gap_of_invariant_max`, `tight_increment_limits`, `no_tight_gap`](Shocks/Tightness.lean), [`probability_match`](Shocks/Control.lean), [`sheet_cutoff`, `branch_cutoff`](Shocks/Cutoff.lean), [`compare_increment`](Shocks/IncrementComparison.lean) | Deterministic-time tightness, localization and the limiting contradiction. |
| 4.8 | [`gap_restart`, `reference_law`, `observed_match`](Shocks/Observed.lean), [`reference_increment`, `exclude_V`, `proposition_4_8`](Shocks/Exclusion.lean) | No invariant probability law for the pinned KPZ fixed point concentrates on V₀(θ) for θ > 0. The proof constructs the auxiliary horizon. |
| 4.5 + 4.8 | [`EndSlopes.drift`, `InvariantPinned.brownian`, `brownian_of_endSlopes`](Shocks/Classification.lean) | Any invariant law with deterministic ordered end slopes is Brownian. |
| 1.3 | [`brownianLaw_exists`, `BrownianLaw.extremal`, `classification_of_fixed_slopes`](Shocks/Extremal.lean) | Existence for every real drift, invariance, and extremality under nontrivial convex mixtures. The full equivalence is conditional on Proposition 4.4. |
| 4.2 and Appendix B | [`discrete_direction`, `backward_directions`](Shocks/IntegerDirection.lean) | On one event of probability one, every backward chain maximizing across negative integer time slices has finite limiting speed. |
| 4.3 | [`stationary_escape`, `ordered_speeds`, `stationary_speed_tails`](Shocks/Escape.lean) | Constant speeds on both spatial tails from ordered paths with limiting speeds, spatial monotonicity and stationary two-point speed laws. Instantiating the hypotheses for an eternal solution remains open. |
| 4.4 | [`ExtremalPinned.zero_one`, `EndSlopes.evolve`, `deterministic_ends`](Shocks/Conserved.lean) | Given almost-sure existence of finite ordered slopes, extremality makes them deterministic. [`classification_of_ordered_ends`](Shocks/Conserved.lean) gives the resulting reduction of 1.3. |

### Proof details

For C.6 the graph construction uses a second, smaller penalty to bound maximizers uniformly on a convergent sequence. The compact-open limit then determines each recorded supremum. C.1 extends convergence to every positive penalty.

For C.4–C.5, move the initial path into the kernel and apply the stationary-horizon compact maximum theorem with zero initial data. This permits arbitrary negative tails and subquadratic positive growth. The proof works pathwise assuming `GlobalParabolicBound`, `SliceContinuous` and strictly ordered times. The measurable version in `Feller.lean` uses one exceptional set for all initial profiles. Dominated convergence gives continuity of the transition expectation after any continuous centering of the finite vector.

For 2.3 the two branches can tie on an interval. At its left endpoint the right branch strictly loses on the excluded left half-line. Thus when the right branch ties or wins after evolution it has a maximizer in the retained half-line. The reverse implication follows by comparing the two restricted suprema. Interchanging branches gives the right endpoint.

For 5.1, tightness at the origin and the deterministic error bound control both endpoints with the same error estimate. For 5.4, joint invariance identifies the law of the centered height difference. The two individual Brownian growth estimates then give the required bound on the entire real line.

For (4.7), the upper queue output to the left of zero uses only the lower input's past and the independent second path. The lower output to the right of zero uses only the lower input's future. Thus the two evaluations at opposite characteristics are independent. Their Gaussian means agree and the variances add to 4θ after rescaling.

For 4.6, skew stationarity cancels the two linear drifts. After adding the same parabolic correction to each shifted height, the cube-root rescaling has a fixed marginal law. The ratio of the cube-root and square-root scales goes to zero. This removes both shifted heights without any assumption of independence between them.

For 1.4(iii), the initial profile is the maximum of the two paths. The left and right interfaces start at the respective ends of their initial tie interval. The limit of each position divided by the square root of time is centered Gaussian with variance 1/(4θ). The time parameter may be any family of positive times tending to infinity along a countably generated filter.

To transfer from a horizon realization to an arbitrary pair of law νθ, the signs of the gap at rational points recover both endpoints by a measurable inverse. This gives the joint law of the two positions and the height at zero as a function of just the slab and the pair. The reference horizon is placed on a product space independent of the landscape.

For 4.7, use the continuous split
$$f_-(x)=f(x)-\max(4\theta x,0),\qquad f_+(x)=f(x)-\max(-4\theta x,0).$$
Each branch retains one unmodified half-line. The opposite tail changes slope by 4θ. This handles the mismatch between the coefficient θ on the linear pieces printed in (4.8) and the slopes ±2θ required by Y(θ).

For 4.8, suppose the pinned maximum has a stationary law supported on V(θ). Split the profile into two branches and evolve them on the same landscape. Attraction and the stationary maximum give tightness of the height gap at integer times. For each fixed lag, the restart identity expresses the increment of the gap using the two centered profiles and a fresh slab. Attraction couples these profiles to a stationary horizon on every compact interval with probability tending to one. The quadratic bounds localize the relevant maxima, so the limiting increment has the stationary-horizon gap law for that lag. Tightness of the original gaps would then make these limiting laws uniformly tight in the lag, contradicting Proposition 4.6.

To get a direction on integer time slices, compare each intermediate maximizer to the extreme seams of signed Busemann rays. The ray comparison at one fixed slice bounds the set of possible directions. Taking its supremum and comparing on both sides proves existence of the limiting speed. Space-time reflection converts the forward result into a simultaneous statement for all backward chains.

For 4.3, sample the paths at times −n for integers n ≥ 0. If two distinct positive speeds straddle a rational threshold, the slower path eventually passes the other starting location. Path ordering prevents the event from recurring far enough into the past. Stationarity therefore forces its probability to vanish. Reflection treats negative speeds. Monotonicity extends the rational comparisons to both real spatial tails.

For 4.4, conditioning an invariant law on a conserved event gives another invariant law. The event and its complement then provide a convex decomposition, so each conserved event has probability zero or one under an extremal law. Measure the limiting slope along each integer half-line by comparing it with all rational thresholds. These events are conserved because the evolution preserves finite limiting slopes. The complete collection of rational comparisons determines each slope.

For 1.3, write the left and right slopes as 2a and 2b with a ≤ b. Proposition 4.8 excludes a = −b with b positive. In all other cases, the path belongs to the attraction basin of direction a when a + b < 0, and direction b otherwise. Invariance and convergence in distribution identify the law. Conversely, the stationary horizon realizes every Brownian law of variance parameter 2 and proves invariance. Both components of a nontrivial invariant mixture representing such a law must have the same slope by absolute continuity. Uniqueness for that slope gives extremality.

## Dependencies

* [StationaryHorizon.Main](Horizon/StationaryHorizon/Main.lean) proves joint invariance and attraction with the directed landscape and horizon law hypotheses. Its upper semicontinuous initial data have a linear upper bound. The slope conversion is in `Slopes.toUC`. The general variational estimates instead use the graph construction above.
* [StationaryHorizon.ExitOrder](Horizon/StationaryHorizon/ExitOrder.lean) supplies comparison at ordered maximizing exits. For Proposition 4.4 the proposed argument compares an eternal solution with two rational Busemann directions and then takes limits in the slopes.
* The proof of 1.4(iii) uses Proposition 4.6 and Lemmas 5.1 and 5.4. The height difference is also needed for the V-shaped exclusion in Section 4.
* The other branches require Brownian path decomposition, reversal and drifted Bessel estimates, the meander limit for 1.2, and asymptotic independence with the GOE law for 1.4(ii). The candidate Airy mixing argument still needs both mixing and the supremum law.

## Remaining proof dependencies

1. **Invariant pairs.** Establish the invariant-law and extremality claims for the projected processes.
2. **Extremal classification.** Construct the stationary history at integer times with independent future slabs. Verify consistency and the stationary two-point speed laws for rightmost maximizing chains, then derive slopes by exit comparison with rational Busemann directions.
3. **Shock-frame law.** Derive the needed Brownian passage, Pitman and reversal identities and then identify the recentered coupling in Theorem 3.5. Verify Bessel scaling and localization separately for the fluctuations in 1.4(i).
4. **Open-system limit.** Prove Denisov's decomposition, the tilted minimum law and convergence of the drifted meanders. Control both distances to the boundaries before applying compact-window convergence.
5. **Deterministic initial data.** The proposed alternative uses mixing of the Airy process to separate two translated parabolic suprema. It needs a proof of the GOE supremum identity in the paper's normalization as well as joint convergence and localization. Neither input is assumed in the project.

These are proposed routes. The Airy mixing argument still needs verification.

## Checks for the Brownian calculations

Before using (3.38)–(3.39), check the Rayleigh transform by integration by parts. The boundary term is 1 and the remaining Gaussian integral carries the factor $a e^{a^2/2}$. For (D.7), check normalization on the constant observable 1 and divide the weighted expectation by the total weight. These checks are pending formal proofs.

## Build and dependency notes

The Lean toolchain is `v4.35.0-rc2`. Git pins the stationary-horizon project at `c8e20464581bbff13a1d90b60e3c8cd81d0434d4`. The checked-in Lake manifest uses its existing KPZBoundary package. This preserves the order in which the overlapping upstream libraries are resolved.

The full project built successfully. The [audit](Audit.lean) checked 150 declarations. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.
