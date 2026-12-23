# Theorem correspondence

Numbering follows [arXiv v3](https://arxiv.org/pdf/2508.15598v3). The table separates the three regimes of Theorem 1.4.

| Result | Target | Status |
| --- | --- | --- |
| 1.1 | Invariance viewed from a shock | Proved in [`theorem_1_1`](Shocks/Theorem11.lean) by identifying the normalized crossing law. |
| 1.2 | Recentered open-system limit | Proved in [`theorem_1_2`](Shocks/Theorem12.lean), including the uniform location limit and the whole-line profile limit. |
| 1.3 | Classification of extremal invariant laws | Proved in [`theorem_1_3`](Shocks/Theorem13.lean), including the existence of limiting slopes. |
| 1.4(i) | Shock-frame fluctuations | Proved in [`theorem_1_4_i`](Shocks/RadialCLT.lean) for the independent Brownian and radial initial data in Theorem 1.1. |
| 1.4(ii) | Deterministic initial slopes | Width limit proved. Both position limits are derived in terms of independent flat heights. The GOE identification remains open. |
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
| 1.4(i) | [`diffusive_error`](Shocks/Diffusive.lean), [`penalized_limit`](Shocks/Penalized.lean), [`radialError_local`](Shocks/Radial.lean), [`scaledScore_eq`](Shocks/RadialScore.lean) | Landscape error on the square-root scale and the centered radial score at each characteristic |
| 1.4(i) | [`side_limit`](Shocks/HalfLimit.lean), [`competition_mono`, `front_brackets`](Shocks/FrontBounds.lean), [`competition_limit`, `radial_fronts`](Shocks/RadialFronts.lean) | Both endpoints converge to the same function of four path evaluations under Brownian rescaling, for every regular landscape and continuous input paths with zero limiting slopes. |
| 5.2 | [`tiltedSheet_law`, `tilted_max`, `linear_scaling`](Shocks/LinearScaling.lean) | Scaling of linear initial data as a continuous profile, simultaneously for all spatial locations |
| 5.6 | [`linear_gap_law`, `section_stationary`, `peak_law`, `peakGap_law`](Shocks/AiryPeaks.lean) | Exact finite-time law of the height gap as the difference of two parabolic maxima of one stationary path. Each marginal has the unit flat height law. |
| 5.6 | [`topRow_mixing`, `section_topRow`, `section_mixing_nat`](Shocks/SectionMixing.lean) | Integer shift mixing for arbitrary Borel events on the section path |
| 5.6 | [`mixing_real`, `section_mixing`](Shocks/RealMixing.lean), [`joint_limit`](Shocks/JointLimit.lean), [`independent_peaks`, `linear_height_limit`](Shocks/FlatLimit.lean) | Mixing for all real separations and convergence to a difference of independent unit flat heights |
| 5.6 | [`flat_cdf`, `grid_cdf`, `grid_limit`](Shocks/FlatCDF.lean) | CDF of the unit flat height as a limit of finite-grid Airy Fredholm series, for any enumeration with dense range |
| 1.4(ii) | [`extendedCDF_eq`](Shocks/ExtendedAiry.lean), [`flat_cdf_of_extended`](Shocks/AiryComparison.lean) | The two spectral branches give the same finite-dimensional laws as the extended Airy kernel written with a Gaussian correction. These laws determine the probability of staying below the parabola. |
| 1.4(ii) | [`scaledHeight_of_maximum`, `wedge_limit_of_scaledHeight`](Shocks/ScaledHeight.lean) | Transfer a law for the attained maximum of any such continuous row to the scaled flat height, then to both limiting positions with two independent copies. |
| 1.4(ii) | [`flat_interface_limit`](Shocks/FlatLimit.lean), [`wedge_eq`, `normalization`, `wedge_limit`](Shocks/Wedge.lean) | For $2θ\lvert x\rvert$ with initial cut at zero, the rescaled width vanishes and the positions converge to the difference of two independent scaled flat heights divided by 2^(8/3)θ. The GOE identity for the marginal remains open. |
| 1.4(i) | [`BrownianInputs.scaling`, `BrownianInputs.intercept_law`](Shocks/BrownianInputs.lean), [`fronts_law`](Shocks/RadialObservation.lean), [`theorem_1_4_i`](Shocks/RadialCLT.lean) | Transfer to any initial path with the specified distribution, independent of the forward slabs. The right endpoint divided by √t converges in law to a centered Gaussian of variance 1/(4θ). |
| 3.3, 3.5 | [`ProperGap.strict_ae`](Shocks/LevelPair.lean), [`marked_transport`](Shocks/Transport.lean), [`shockIntensity_support`, `shockIntensity_mass`](Shocks/Palm.lean), [`shockIntensity_evolution`](Shocks/PalmEvolution.lean) | Almost every level has a unique crossing. A spatial transport identity compares the output marks counted by their initial and final positions. |
| 3.5 | [`slabUpdate_shift`](Shocks/SlabUpdate.lean), [`pinnedUpdate_shift`, `evolveFrame_levelPair`](Shocks/UpdateCovariance.lean), [`markedInput_preserving`](Shocks/MarkedInput.lean), [`shockIntensity_invariant`](Shocks/PalmInvariance.lean) | A shift to the selected initial crossing preserves the slab law. Evolving the selected mark gives the corresponding output mark. |
| 3.1, 3.5 | [`nu_spatial`, `nu_temporal`, `nu_shockIntensity_invariant`](Shocks/HorizonIntensity.lean), [`nu_shockIntensity_mass`, `crossingLaw_probability`, `crossingLaw_invariant`](Shocks/CrossingLaw.lean) | For the stationary horizon pair, the measure of crossings has mass 4θ per unit interval. After normalization, the pair law is invariant under evolution and recentering at the right endpoint. |
| 1.1 | [`crossingLaw_stationary`](Shocks/CrossingLaw.lean), [`maxPath_mem`, `stationary_of_crossingLaw`](Shocks/SingleStationary.lean) | Unique shock and stationarity for any initial profile with the maximum law of the normalized pair and independent of the forward slabs. |
| 1.1 | [`gridCut_tendsto`](Shocks/GridCut.lean), [`CellFactor.grid`](Shocks/CellFactor.lean), [`CellFactor.at_cut`](Shocks/CutLimit.lean) | Independence on deterministic intervals passes to a random cut of continuous processes by rounding the cut upward. |
| 1.1 | [`levelWindow_product`](Shocks/LevelWindow.lean) | Under level sampling, a future mark is independent of the past if it is independent of the past mark and all preceding height increments jointly at each deterministic cut. |
| 1.1 | [`crossingLaw_product`](Shocks/SampleLaw.lean), [`queue_contact`](Shocks/QueueContact.lean), [`freshRight_at_level`](Shocks/FreshRight.lean) | The rightmost point of a marked level is a queue contact. From that point the upper profile is determined by the two future input increments. |
| 1.1 | [`splitLines_law`](Shocks/SplitLines.lean), [`rightModel_law`](Shocks/RightModel.lean), [`pastTest_eq`](Shocks/PastRows.lean), [`pastTest_shift`](Shocks/ShiftRows.lean) | The independent sum and difference coordinates identify the fresh profile law. The past suffices to compute the sampled height increment. |
| 1.1 | [`freshRight_independent`](Shocks/QueueIndependence.lean), [`queue_crossing_product`](Shocks/QueueProduct.lean), [`nu_crossing_product`](Shocks/HorizonProduct.lean) | At a sampled crossing of the stationary horizon the right profile has the required half-line law independently of the left profile. |
| 1.1 | [`ProperGap.mirror_mark`](Shocks/MirrorPair.lean), [`crossingLaw_reverse`](Shocks/MirrorLaw.lean), [`nu_crossing_sides`](Shocks/HorizonSides.lean) | Reflection preserves level sampling and identifies the left profile law, giving the product law of both sides. |
| 1.1 | [`BrownianInputs.radial_sides`](Shocks/RadialHalves.lean), [`crossingLaw_radial`, `theorem_1_1`](Shocks/Theorem11.lean) | Equality of the whole-line laws, almost sure uniqueness of the shock for each fixed positive time, and invariance after recentering. |
| 1.2 | [`record_fold`, `pitman_fold`](Shocks/FoldRecord.lean), [`recoverAt_fold`](Shocks/RecordRecovery.lean) | Folding the Brownian driver at a record level preserves its Pitman transform. The transformed path and the new record determine the folded path on the window. |
| 1.2 | [`pitman_driver_integral`](Shocks/StoppedDriver.lean), [`driver_balance`](Shocks/RecordBalance.lean), [`folded_wiener_identity`](Shocks/FoldedWiener.lean) | An exact identity for every nonnegative measurable test on the stopped path, via terminal conditional uniformity and integration over the triangular region of record levels. |
| 1.2 | [`meanMax_rate`](Shocks/MeanMaximum.lean), [`firstMax_fold_le`](Shocks/FirstMaximum.lean), [`rawTilt_firstBy`, `rawTilt_mass`](Shocks/TiltMass.lean) | The mean record grows linearly. The probability of reaching the folded maximum by a given time and the total mass have exact formulas. |
| 1.2 (1.4) | [`fraction_firstBy`](Shocks/Fraction.lean), [`unit_cdf_limit`](Shocks/UnitCDF.lean), [`uniformInterval_limit`](Shocks/UniformInterval.lean), [`maxFraction_limit`](Shocks/MaximumLocation.lean), [`openNoise_density`, `theorem_1_2_location`](Shocks/OpenNoise.lean) | For the density in Theorem 1.2 with a = √2 θ, the position of the first minimum divided by the window length converges weakly to the uniform law on [0,1]. |
| 1.2 | [`recordCut_mem`](Shocks/RecordWindow.lean), [`markedRecords_probability`](Shocks/MarkedRecords.lean), [`sampled_product`](Shocks/RecordProduct.lean) | Bias a drifted Brownian path by its running maximum and sample a record level. The increments after the associated cut are independent of the reversed past. |
| 1.2 | [`singleRecord.fold_peak`](Shocks/SingleRecord.lean), [`marked_wings_law`](Shocks/MarkedWings.lean) | Almost every sampled level gives a unique maximum after folding. The right wing, extended with the fresh path, has exactly the radial law independently of the left wing. |
| 1.2 | [`reverseWindow_law`](Shocks/ReverseWindow.lean), [`tilted_reversal`](Shocks/TiltReversal.lean), [`rawTilt_mixture`](Shocks/TiltMixture.lean) | Time reversal with height recentering preserves the tilted law. Its stopped distribution splits into unmarked and marked terms. |
| 1.2 | [`weak_of_windows`](Shocks/WeakWindows.lean), [`weak_of_stopped_pair`](Shocks/CompactWindows.lean) | Weak convergence on all integer-sized windows determines weak convergence of continuous paths on the half-line and of pairs of such paths. |
| 1.2 | [`stopped_error`](Shocks/SampleComparison.lean), [`sampled_edge_small`](Shocks/EdgeBounds.lean), [`weak_of_marked`](Shocks/MarkTransfer.lean), [`reverse_sample`](Shocks/ReversedWing.lean) | A comparison uniform over events and estimates on both distances to the boundary transfer the limits to the original tilt. |
| 1.2 | [`rightWing_limit`](Shocks/RightWingLimit.lean), [`wingPair_limit`](Shocks/WingLimit.lean) | The two sides of the centered noise converge jointly to independent three-dimensional Brownian norms with drift. |
| 1.2 | [`noiseCut_law`](Shocks/NoiseCut.lean), [`observedWings_law`](Shocks/AddNoise.lean), [`observedWings_limit`](Shocks/NoisyWingLimit.lean) | Adding the independent Brownian path preserves the two-sided limit with the required clipping at the original endpoints. |
| 1.2 (1.5) | [`scaleSum_law`](Shocks/ScaleSum.lean), [`joinedProfile_law`](Shocks/JoinedProfile.lean), [`openProfile_eval`](Shocks/OpenProfile.lean), [`theorem_1_2`](Shocks/Theorem12.lean) | The full rescaled profile, with constant extension, converges in law on continuous functions on the whole real line to the law in Theorem 1.1. |
| D.1 | [`nextPitman_event`, `pitman_reflection_integral`](Shocks/PitmanKernel.lean) | The endpoint constraints and the integral identity for the reflected one-step kernel. |
| D.1(i) | [`wiener_record_joint`](Shocks/BrownianReflection.lean), [`recordModel_joint`](Shocks/RecordModel.lean), [`wiener_record_law`](Shocks/RecordJointLaw.lean) | Joint law of a Brownian endpoint and its running maximum from an independent Gaussian and uniform variable. |
| D.1(i) | [`pitman_step_law`](Shocks/PitmanStep.lean), [`pitman_averaged_density`](Shocks/PitmanAngle.lean), [`pitman_mixture`](Shocks/PitmanMixture.lean) | Exact Brownian transition below a terminal barrier. Averaging the starting coordinate over the allowed interval gives a difference of two Gaussian densities integrated over the new radius. |
| D.1(i) | [`pitman_entrance`](Shocks/PitmanEntrance.lean), [`pitman_entrance_law`, `pitman_transition_law`](Shocks/PitmanStrip.lean) | Joint measures of the driver and transformed height for the first step from zero and for subsequent steps with a uniform starting coordinate. |
| D.1(i) | [`stripLaw_integral`, `stripLaw_uniform`](Shocks/PitmanUniform.lean) | Under either joint law, one may replace any nonnegative measurable observable by its average over the driving coordinate at fixed transformed height. |
| D.1(i) | [`pitmanNext_uniform`](Shocks/PitmanTransfer.lean), [`pitman_history_uniform`](Shocks/PitmanHistory.lean) | The driving coordinate remains conditionally uniform after observing any finite set of earlier positive-time heights. |
| D.1(i) | [`planar_integral`, `radius_change`](Shocks/PlanarGaussian.lean), [`axisRadius_pitman`](Shocks/AxisRadius.lean) | A centered Gaussian triple has the same joint law of first coordinate and radius as the Brownian driver and Pitman height at one time. |
| D.1(i) | [`axisTilt_density`](Shocks/AxisTilt.lean), [`radialNext_pitman`](Shocks/RadialTransition.lean) | The norm of a Gaussian triple shifted by a positive radius along the first axis has the Pitman transition law averaged over the initial driver. |
| D.1(i) | [`tripleEval_law`](Shocks/WienerTriple.lean), [`align_triple`, `radialNext_vector`](Shocks/TripleRotation.lean), [`radial_restart_integral`](Shocks/TripleRestart.lean) | Rotations and restart of the entire Wiener triple give the radial transition from an arbitrary starting vector. |
| D.1(i) | [`pitman_radial_finite`](Shocks/PitmanFinite.lean), [`pathLaw_ext`](Shocks/PathTests.lean), [`pitman_driftless`](Shocks/PitmanDriftless.lean) | The driftless Pitman transform has the law of the Euclidean norm of three independent standard Brownian motions on continuous paths. |
| D.1(i) | [`direction_integral`](Shocks/UniformScale.lean), [`radial_uniform`](Shocks/RandomProjection.lean) | Conditional on the entire radial path, the first coordinate of the triple at a fixed positive time is uniform between the two signed radii. |
| D.1(i) | [`wiener_tilt_integral`](Shocks/WienerTilt.lean), [`radial_tilt_integral`](Shocks/RadialTilt.lean), [`pitman_with_drift`](Shocks/PitmanDrift.lean) | The forward Pitman theorem on continuous paths for every real drift, via a finite-interval likelihood ratio. |
| D.1(ii) | [`pitman_append`, `pitman_future_min`, `pitman_inverse`, `pitman_future_law`](Shocks/PitmanPath.lean) | Pathwise reconstruction of the driver by future minima for continuous paths tending to infinity. [`pitman_inverse_with_drift`](Shocks/PitmanInverse.lean) proves the inverse law for positive drift, simultaneously at all times. |
| 3.3, 3.5 → 1.1 | [`lemma_3_3`, `strictFrame_unique`, `frame_to_interface`, `shock_of_pair_law`](Shocks/ShockFrame.lean) | Only countably many shifts can give distinct endpoints. Invariance of pairs centered at the right shock, under a law with unique crossing at zero, implies equality of the two interfaces and stationarity of the recentered maximum. |
| 5.7 | [`exists_cone`, `cone_tail`, `gap_cone`](Shocks/Cone.lean), [`lemma_5_7`, `linear_interface_limit`](Shocks/LinearFluctuations.lean) | Full spatial envelope estimate with linear data. Both interface limits and the width estimate follow from the height limit. |
| 5.4 | [`stationary_envelope`](Shocks/StationaryEnvelope.lean), [`centered_gap_law`, `initialGap_error`](Shocks/HorizonGap.lean), [`lemma_5_4`](Shocks/Joint.lean) | A horizon realization with the landscape and horizon laws, càdlàg paths and independence from the forward slabs as in 2.10. |
| (4.7) | [`queue_past_congr`, `opposite_sides`, `equation_4_7`](Shocks/Characteristics.lean) | Exact centered Gaussian law at every positive time with variance 4θ |
| 4.6 | [`unitInput_law`, `unitSheet_law`, `shifted_height_law`](Shocks/ShiftedHeight.lean), [`clt_from_marginals`, `proposition_4_6`](Shocks/HeightCLT.lean) | Height difference on the square-root time scale for horizon initial data |
| 1.4(iii) | [`horizon_mem_X`, `joint_properties`, `theorem_1_4_iii`](Shocks/JointFluctuations.lean) | Both Gaussian limits and convergence in probability of the scaled width for a stationary horizon independent of the forward slabs |
| 2.9, 4.6, 1.4(iii) | [`observe_eq`](Shocks/PairObservation.lean), [`nu`, `observation_law`, `nu_fluctuations`](Shocks/NuFluctuations.lean) | Any pair with law νθ independent of the forward slabs. No coupling to a full horizon is required. |
| 2.6, 4.7 | [`continuous_joinProfiles`, `lemma_2_6`, `lemma_4_7`, `splitV_evolution`](Shocks/Split.lean) | Continuous right inverse of the pointwise maximum and its evolution |
| 4.8 | [`tight_gap_of_invariant_max`, `tight_increment_limits`, `no_tight_gap`](Shocks/Tightness.lean), [`probability_match`](Shocks/Control.lean), [`sheet_cutoff`, `branch_cutoff`](Shocks/Cutoff.lean), [`compare_increment`](Shocks/IncrementComparison.lean) | Deterministic-time tightness, localization and the limiting contradiction. |
| 4.8 | [`gap_restart`, `reference_law`, `observed_match`](Shocks/Observed.lean), [`reference_increment`, `exclude_V`, `proposition_4_8`](Shocks/Exclusion.lean) | No invariant probability law for the pinned KPZ fixed point concentrates on V₀(θ) for θ > 0. The proof constructs the auxiliary horizon. |
| 4.5 + 4.8 | [`EndSlopes.drift`, `InvariantPinned.brownian`, `brownian_of_endSlopes`](Shocks/Classification.lean) | Any invariant law with deterministic ordered end slopes is Brownian. |
| 4.1 | [`ReverseSystem.exists_process`](Shocks/ReverseSystem.lean), [`advance_law`](Shocks/Windows.lean), [`stationary_past`](Shocks/StationaryPast.lean), [`StationaryPast.evolution`, `StationaryPast.layer_law`](Shocks/PastEvolution.lean) | Stationary history at nonpositive integer times, with the full landscape and independence of future slabs at each step. This suffices for the classification. |
| 4.2 | [`best_spec`, `best_mono`, `best_restart`](Shocks/Rightmost.lean), [`Coherent.chain`](Shocks/Ancestors.lean) | Measurable rightmost maximizing ancestors, spatial ordering and consistent tie breaking at intermediate times |
| 4.2 and Appendix B | [`discrete_direction`, `backward_directions`](Shocks/IntegerDirection.lean) | On one event of probability one, every backward chain maximizing across negative integer time slices has finite limiting speed. |
| 4.3 | [`stationary_escape`, `ordered_speeds`, `stationary_speed_tails`](Shocks/Escape.lean) | Constant speeds on both spatial tails from ordered paths with limiting speeds, spatial monotonicity and stationary two-point speed laws. |
| 4.3 | [`StationaryPast.directed`, `StationaryPast.speed_law`, `StationaryPast.speed_tails`](Shocks/Ancestors.lean) | Existence of speeds, stationarity of their two-point laws and almost-sure constancy on each spatial tail at time zero |
| 4.4 | [`Coherent.lower_increment`, `Coherent.upper_increment`, `ordered_endSlopes`](Shocks/SpeedSlopes.lean), [`measurableSet_ordered_ends`](Shocks/EndBorel.lean), [`InvariantPinned.ordered_ends`](Shocks/Theorem13.lean) | Almost every profile under any pinned invariant law has two finite ordered limiting slopes. |
| 4.4 | [`ExtremalPinned.zero_one`, `EndSlopes.evolve`, `deterministic_ends`](Shocks/Conserved.lean), [`proposition_4_4`](Shocks/Theorem13.lean) | Extremality makes both slopes deterministic. |
| 1.3 | [`brownianLaw_exists`, `BrownianLaw.extremal`, `classification_of_fixed_slopes`](Shocks/Extremal.lean), [`theorem_1_3`](Shocks/Theorem13.lean) | For every directed landscape law, a probability on CFP is extremal among invariant laws of the pinned flow exactly when it is two-sided Brownian with variance parameter 2 and drift 2d for some real d. |

### Proof details

For C.6 the graph construction uses a second, smaller penalty to bound maximizers uniformly on a convergent sequence. The compact-open limit then determines each recorded supremum. C.1 extends convergence to every positive penalty.

For C.4–C.5, move the initial path into the kernel and apply the stationary-horizon compact maximum theorem with zero initial data. This permits arbitrary negative tails and subquadratic positive growth. The proof works pathwise assuming `GlobalParabolicBound`, `SliceContinuous` and strictly ordered times. The measurable version in `Feller.lean` uses one exceptional set for all initial profiles. Dominated convergence gives continuity of the transition expectation after any continuous centering of the finite vector.

For 2.3 the two branches can tie on an interval. At its left endpoint the right branch strictly loses on the excluded left half-line. Thus when the right branch ties or wins after evolution it has a maximizer in the retained half-line. The reverse implication follows by comparing the two restricted suprema. Interchanging branches gives the right endpoint.

For 5.1, tightness at the origin and the deterministic error bound control both endpoints with the same error estimate. For 5.4, joint invariance identifies the law of the centered height difference. The two individual Brownian growth estimates then give the required bound on the entire real line.

For (4.7), the upper queue output to the left of zero uses only the lower input's past and the independent second path. The lower output to the right of zero uses only the lower input's future. Thus the two evaluations at opposite characteristics are independent. Their Gaussian means agree and the variances add to 4θ after rescaling.

For 4.6, skew stationarity cancels the two linear drifts. After adding the same parabolic correction to each shifted height, the cube-root rescaling has a fixed marginal law. The ratio of the cube-root and square-root scales goes to zero. This removes both shifted heights without any assumption of independence between them.

For 1.4(i), write the initial data as a scalar path plus the norm of a three-dimensional path with drift in the first coordinate. Rescale each undrifted path by replacing B(x) with √t B(x/t). At location √t a, divide the variational problem into its positive and negative starting half-lines. On each half-line set the starting point to ±ty with y ≥ 0. After subtracting θ²t and dividing by √t, the leading penalty is −√t (y − θ)². The landscape error vanishes uniformly with weight 1 + y. At y near θ, the radial term contributes just the signed first coordinate of the undrifted vector in the limit. This local limit and a linear bound on the tails determine each supremum. The limiting difference has slope 4θ, so strict signs on the two sides of its zero trap both rescaled interfaces.

The limiting zero is (B₀(−θ) − B₀(θ) − B₁(−θ) − B₁(θ))/(4θ). The difference of the two B₀ evaluations and the sum of the two B₁ evaluations supply independent centered Gaussian terms of variance 2θ each. For each time the scaled four paths have their original law. A measurable split of the initial profile at zero expresses both interfaces in terms of that profile and one slab. This transfers the limit from a product coupling to the original input law without assuming Theorem 1.1.

For 5.7 let q be the cube root of time. For each slope 2a, shift the starting coordinate by at, rescale space by q² and divide the corrected height by q. The resulting path has the unit flat law. A continuous path with zero limiting slopes has a centered absolute increment bounded by r + b|x| for every r > 0 with a suitable b. A single deterministic b suffices with arbitrarily high probability. In the original coordinates, the linear cost in the envelope absorbs the b term for large q. A union bound handles the two dependent branches.

For 5.6 the centered section is A(x) = L((x,0),(0,1)) + x². The same change of variables at the origin expresses each corrected height as the supremum of A(y + aq) − y² over y. Translation invariance reduces the centers to 0 and 2θq. Airy sheet reflection and the top-row coupling identify the section law with the reversed detrended top row. The two-block Fredholm series limit in the pinned dependency gives mixing of upper cylinders at integer separations. Extension from the generating family gives mixing for all Borel events.

For real separations, approximate a target event from inside by a compact set and outside by an open set. The tube lemma puts every sufficiently small translate of the compact set inside the open set. This implies uniform continuity of the shifted correlation. Cover the unit interval by finitely many neighborhoods and apply integer mixing at the corresponding offsets. Applying real mixing to the two parabolic maxima gives convergence on lower rectangles. The fixed marginal laws give tightness and determine the product limit, even if the marginals have atoms.

Write H for the height at the origin at time one for flat initial data. For 1.4(ii), Lean proves that both interfaces divided by the cube root of time converge to (H₁ − H₂)/(4θ), for independent copies H₁ and H₂. Equivalently the numerator is the difference of two copies of 2^(2/3)H with denominator 2^(8/3)θ. The law of H below threshold b is the probability that the detrended Airy top row stays below b + x² for every real x. Continuity reduces this event to any countable dense set of times. The unproved step is to identify 2^(2/3)H with the conventional Tracy–Widom GOE law.

For the stationarity claim, start with two directions of the stationary horizon. Integrate over the level of their difference using Lebesgue measure. Assign each level to the rightmost crossing and keep those assigned to [0,1). The selected mark consists of the two profiles translated and pinned at this crossing. The expected number of levels, measured by length, is the expected increase of the gap on [0,1], namely 4θ. Dividing by 4θ gives the probability law `crossingLaw`.

When the profiles evolve, the level relative to the new origin changes by the difference of the two evolved heights at zero. Lebesgue measure is invariant under that translation. Count the output marks by their initial and final integer cells. Spatial stationarity gives equal mass to transfers from cell 0 to cell n and from cell −n to cell 0. Summing over n proves that the count in cell 0 is unchanged, with no integrability assumption on the displacement. Horizon invariance then gives the same mark law after evolution. This proof avoids a limit over large random height shifts.

For 3.3, each positive-length tie interval contains a rational point that determines the corresponding vertical shift. For the implication from 3.5 to 1.1, strict signs at rational points characterize uniqueness of the crossing at zero within the class of monotone gaps. The recentered pair inherits this measurable event from its initial law. Taking the maximum commutes with both evolution and recentering at the common height.

For 1.4(iii), the initial profile is the maximum of the two paths. The left and right interfaces start at the respective ends of their initial tie interval. The limit of each position divided by the square root of time is centered Gaussian with variance 1/(4θ). The time parameter may be any family of positive times tending to infinity along a countably generated filter.

To transfer from a horizon realization to an arbitrary pair of law νθ, the signs of the gap at rational points recover both endpoints by a measurable inverse. This gives the joint law of the two positions and the height at zero as a function of just the slab and the pair. The reference horizon is placed on a product space independent of the landscape.

For 4.7, use the continuous split
$$f_-(x)=f(x)-\max(4\theta x,0),\qquad f_+(x)=f(x)-\max(-4\theta x,0).$$
Each branch retains one unmodified half-line. The opposite tail changes slope by 4θ. This handles the mismatch between the coefficient θ on the linear pieces printed in (4.8) and the slopes ±2θ required by Y(θ).

For 4.8, suppose the pinned maximum has a stationary law supported on V(θ). Split the profile into two branches and evolve them on the same landscape. Attraction and the stationary maximum give tightness of the height gap at integer times. For each fixed lag, the restart identity expresses the increment of the gap using the two centered profiles and a fresh slab. Attraction couples these profiles to a stationary horizon on every compact interval with probability tending to one. The quadratic bounds localize the relevant maxima, so the limiting increment has the stationary-horizon gap law for that lag. Tightness of the original gaps would then make these limiting laws uniformly tight in the lag, contradicting Proposition 4.6.

For 4.1, at time −n take a pinned profile independent of the landscape restricted to times from −n onward. Evolve it by one unit, pin again and restrict the landscape to the smaller window. Invariance and independent increments give the next product law. The resulting consistent finite-dimensional laws give a process by the Kolmogorov extension theorem. Reconstructing the entire landscape from the windows makes it possible to compare all chains on one sample. We only use integer observation times for the stationary past.

For 4.2, select the rightmost maximizer by measurable rational cuts. Metric composition gives the restart identity for the selected maximizers, including ties. To get a direction on integer time slices, compare each intermediate maximizer to the extreme seams of signed Busemann rays. The ray comparison at one fixed slice bounds the set of possible directions. Taking its supremum and comparing on both sides proves existence of the limiting speed. Space-time reflection converts the forward result into a simultaneous statement for all backward chains.

For 4.3, the paired ancestors at any fixed lag have the same law at every integer starting time by the product law of the profile and forward slab. Taking the limit of these pairs after scaling by the lag proves stationarity of the two-point speed laws. If two distinct positive speeds straddle a rational threshold, the slower path eventually passes the other starting location. Path ordering prevents the event from recurring far enough into the past. Stationarity therefore forces its probability to vanish. Reflection treats negative speeds. Monotonicity extends the rational comparisons to both real spatial tails.

For 4.4, take a reflected Busemann ray for each rational direction. When the direction exceeds the speed from the right endpoint of an interval, comparison of the two maximizing exits bounds the profile increment above by the Busemann increment. A direction below the speed from the left endpoint gives the lower bound. On each tail, rational directions approaching the common speed squeeze the ratio of the profile to its spatial coordinate. The event of ordered limiting slopes is Borel, so the conclusion transfers back to the original invariant law.

Conditioning an invariant law on a conserved event gives another invariant law. The event and its complement then provide a convex decomposition, so each conserved event has probability zero or one under an extremal law. Measure the limiting slope along each integer half-line by comparing it with all rational thresholds. These events are conserved because the evolution preserves finite limiting slopes. The complete collection of rational comparisons determines each slope.

For 1.3, write the left and right slopes as 2a and 2b with a ≤ b. Proposition 4.8 excludes a = −b with b positive. In all other cases, the path belongs to the attraction basin of direction a when a + b < 0, and direction b otherwise. Invariance and convergence in distribution identify the law. Conversely, the stationary horizon realizes every Brownian law of variance parameter 2 and proves invariance. Both components of a nontrivial invariant mixture representing such a law must have the same slope by absolute continuity. Uniqueness for that slope gives extremality.

For Appendix D, let X be a centered Gaussian with variance t and U uniform on (0,1], independent of X. The joint law of the Brownian endpoint and its maximum at time t is the law of

$$
\left(X,\frac{X+\sqrt{X^2-2t\log U}}{2}\right).
$$

The proof uses reflection at each fixed level and identifies the joint measure on rectangles. Given the current Pitman height r and driver u, each increment and its maximum update both coordinates. Integrating the resulting law over −r < u < r and interchanging the two integrals gives the formula in `pitman_mixture`. This is the unnormalized transition calculation. The conditional uniform law and a finite-time Gaussian tilt then identify the full path law for every drift.

### Identification of the stationary shock profile

The proof samples a height level of the increasing gap between the two stationary horizon profiles, restricted to levels crossed in the unit spatial interval. The expected mass is 4θ. The transport identity gives invariance after normalization. This route uses neither the finite-volume open system nor a limit of two nearby directions.

At a sampled crossing the difference of the Brownian queue inputs equals its running maximum. To the right, taking the half-sum and half-difference of the fresh inputs gives an independent Brownian motion and a Pitman transform of Brownian motion with drift 2θ. To prove independence from the left, round the crossing up on a grid. The mass assigned to each cell is its gap increment, which depends only on the inputs through the upper endpoint. The input increments after that endpoint retain their original law. Continuity gives the product identity at the actual crossing, and reflection about the midpoint of the unit interval gives the same law on the left. Finally, the two halves determine the continuous profile on the whole real line.

The statement `theorem_1_1` allows an initial profile with the specified law on any probability space, independent of the forward landscape slabs. The four independent two-sided Brownian motions defining that law may live on another space. The conclusion `SingleStationary` includes equality of left and right interfaces and the law of the entire recentered profile, for each fixed time t > 0.

### Location of the minimum in the open system

Write $a=\sqrt{2}\theta$, $U=-Z$, $M_t=\max_{s\le t}U_s$ and $R_t=2M_t-U_t$. On $[0,T]$ the weight relative to standard Brownian motion is $\exp(a R_T-a^2 T/2)$. The factor $\exp(-a^2 T/2)$ cancels in normalization. For a path $W$ with running maximum $M(W)$ put $W^k_t=W_t-2(M_t(W)-k)^+$. For every nonnegative measurable test $F$ on stopped paths, Lean proves

$$
\mathbb E_0[F(U)e^{a R_T-a^2T/2}]=
\mathbb E_a\left[F(W)+2a\int_0^{M_T(W)} F(W^k)\,dk\right].
$$

Here the subscripts give the Brownian drift. Conditioning on the stopped Pitman path leaves the terminal record uniform from zero to the terminal Pitman height. Folding preserves the path and moves the terminal record to $k$. Interchanging the two record integrals and integrating the exponential gives the identity.

Write $m(t)=\mathbb E_a M_t(W)$. The total mass is $1+2a m(T)$. For $0<t\le T$, the mass for a first maximizer by time $t$ is $2a m(t)$ plus the corresponding probability for the drifted driver. The bounds $at\le m(t)\le at+\sqrt{t}\,\mathbb E_0 M_1$ give the uniform limit for the first minimum of $Z$.

### How the flat height can be identified

The proof only needs to compare one continuous row. For observations at ordered times, [`extendedCDF_eq`](Shocks/ExtendedAiry.lean) uses the Gaussian complement identity in PathLaws. A sample outside its time-dependent height domain gives a zero row in the Fredholm determinant. This converts the common lower cutoff in the spectral formula to the product of the separate height restrictions. [`flat_cdf_of_extended`](Shocks/AiryComparison.lean) then passes to a countable dense set of times.

The intended input is [`KPZ.point_source`](https://github.com/jsmorph/ballistic-kpz-lean/blob/eccd6f8729f16c61faf1e19ca3ec20140c895e07/KPZ/PointSource.lean) from ballistic-kpz-lean. For the same reference field it supplies the distribution of the point-to-line maximum and convergence to the point-source row. [`AiryTwo.of_exponential`](https://github.com/jsmorph/ballistic-kpz-lean/blob/eccd6f8729f16c61faf1e19ca3ec20140c895e07/KPZ/PointSource/Airy.lean) identifies the parabolically corrected row by its finite-dimensional distributions. [`GOE.tracyWidom_edge` and `GOE.tracyWidom_cdf`](https://github.com/jsmorph/ballistic-kpz-lean/blob/eccd6f8729f16c61faf1e19ca3ec20140c895e07/KPZ/GOE/Limit.lean) identify the target law by the matrix edge limit and the Airy Hankel determinant. This route uses exponential last-passage percolation. The import and specialization of these external results are still pending. The external development uses Lean 4.36.0 and this project uses 4.35.0-rc2.

### The profile at the minimum

The proof works on the product of the open-system noise law and Wiener measure. This realizes independent $Z$ and $B$. It takes the first minimizing time as a measurable convention. In the marked term, ties would force a flat interval of the running maximum at the sampled level. Each such interval contains a rational time, so these levels have zero Lebesgue measure.

At a sampled record the past is unchanged by folding. To the right, the negative of the folded increment is the Pitman transform of the fresh increments. Independence follows by the same grid argument as in Theorem 1.1. The unmarked term has probability $1/(1+2a m(T))$, and the uniform location limit makes the probability of touching either boundary on a fixed window tend to zero. Reversal preserves $R_T$ on pinned paths and gives the left marginal. The product law before clipping gives joint convergence. The proof passes from stopped paths to the compact-open topology by approximating closed events using their restrictions to increasing windows.

Conditionally on the noise path, the cut is deterministic for $B$. Its increments on the two sides have the law of two independent Brownian paths stopped at the corresponding boundaries. Finally, time scaling by two and division by $\sqrt{2}$ preserve the Brownian law and change the radial drift to $2\theta$. The resulting whole-line law is the one used in Theorem 1.1.

## Dependencies

* [StationaryHorizon.Main](Horizon/StationaryHorizon/Main.lean) proves joint invariance and attraction with the directed landscape and horizon law hypotheses. Its upper semicontinuous initial data have a linear upper bound. The slope conversion is in `Slopes.toUC`. The general variational estimates instead use the graph construction above.
* [StationaryHorizon.ExitOrder](Horizon/StationaryHorizon/ExitOrder.lean) supplies comparison at ordered maximizing exits. The proof of Proposition 4.4 uses the quadrangle inequality directly, with calibrated rays from the stationary-horizon project.
* The proof of 1.4(iii) uses Proposition 4.6 and Lemmas 5.1 and 5.4. The height difference is also needed for the V-shaped exclusion in Section 4.

## Remaining proof dependencies

1. **Deterministic initial data.** Identify the unit flat height law with 2^(−2/3) times a Tracy–Widom GOE variable.

## Checks for the Brownian calculations

Before using (3.38)–(3.39), check the Rayleigh transform by integration by parts. The boundary term is 1 and the remaining Gaussian integral carries the factor $a e^{a^2/2}$. For (D.7), check normalization on the constant observable 1 and divide the weighted expectation by the total weight. The proofs of (1.4) and D.1 bypass these calculations.

## Build and dependency notes

The Lean toolchain is `v4.35.0-rc2`. Git pins the stationary-horizon project at `c8e20464581bbff13a1d90b60e3c8cd81d0434d4`. The checked-in Lake manifest uses its existing KPZBoundary package. This preserves the order in which the overlapping upstream libraries are resolved.

The full project built successfully. The [audit](Audit.lean) checked 768 declarations. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.
