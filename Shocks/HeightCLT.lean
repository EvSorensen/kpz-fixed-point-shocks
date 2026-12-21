import Shocks.Characteristics
import Shocks.ShiftedHeight
import Shocks.Fluctuations
import Shocks.HorizonGap

/-! Proposition 4.6. The two shifted heights only need marginal control. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Filter ι}

omit [IsProbabilityMeasure P] in
theorem fixed_law_small {X : ι → Ω → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hx : ∀ i, HasLaw (X i) μ P) {c : ι → ℝ} (hc : Tendsto c l (𝓝 0)) :
    TendstoInMeasure P (fun i ω => c i * X i ω) l 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨R,_,hR⟩ := tail_small μ hδ
  have ht := hc.abs.mul_const R
  rw [abs_zero,zero_mul] at ht
  filter_upwards [ht.eventually (Iio_mem_nhds hr)] with i hi
  have hs : MeasurableSet {x : ℝ | R ≤ |x|} :=
    (isClosed_le continuous_const continuous_id.abs).measurableSet
  have hb : P ((X i) ⁻¹' {x | R ≤ |x|}) < δ := by
    rw [← Measure.map_apply_of_aemeasurable (hx i).aemeasurable hs,(hx i).map_eq]
    exact hR
  refine (measure_mono ?_).trans hb.le
  intro ω hω
  change r ≤ |c i * X i ω| at hω
  rw [abs_mul] at hω
  exact le_of_not_gt fun h => (not_lt_of_ge hω)
    ((mul_le_mul_of_nonneg_left h.le (abs_nonneg _)).trans_lt hi)

theorem gaussian_constant_law {X : ι → Ω → ℝ} {v : ℝ≥0}
    (h : ∀ i, HasLaw (X i) (gaussianReal 0 v) P) :
    TendstoInDistribution X l id (fun _ => P) (gaussianReal 0 v) := by
  refine ⟨fun i => (h i).aemeasurable,measurable_id.aemeasurable,?_⟩
  apply tendsto_const_nhds.congr
  intro i
  apply Subtype.ext
  exact Measure.map_id.trans (h i).map_eq.symm

theorem one_sixth_scale : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/3) / Real.sqrt t) atTop (𝓝 0) := by
  have h := tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)
  apply h.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (t ^ ((1:ℝ)/6))⁻¹ = _
  rw [Real.sqrt_eq_rpow,← Real.rpow_sub ht,show (1:ℝ)/3-1/2 = -(1/6) by ring,
    Real.rpow_neg ht.le]

/-- The last probabilistic step of Proposition 4.6. The two off-origin
heights may be dependent. Each needs only a time-independent marginal
after subtracting the parabolic height and dividing by the cube root. -/
theorem clt_from_marginals [l.IsCountablyGenerated]
    {T : ι → ℝ} (hT : Tendsto T l atTop) (ht : ∀ i, 0 < T i)
    {A B D : ι → Ω → ℝ} {m : ι → ℝ} {v : ℝ≥0}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : ∀ i, HasLaw (fun ω => (A i ω + m i) / (T i)^((1:ℝ)/3)) μ P)
    (hb : ∀ i, HasLaw (fun ω => (B i ω + m i) / (T i)^((1:ℝ)/3)) ν P)
    (hn : ∀ i, HasLaw (fun ω => (Real.sqrt (T i))⁻¹ * (A i ω - B i ω - D i ω))
      (gaussianReal 0 v) P) :
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * D i ω)
      l id (fun _ => P) (gaussianReal 0 v) := by
  let N := fun i ω => (Real.sqrt (T i))⁻¹ * (A i ω - B i ω - D i ω)
  let S := fun i ω => (Real.sqrt (T i))⁻¹ * (A i ω - B i ω)
  have hs : TendstoInMeasure P S l 0 := by
    have hc := one_sixth_scale.comp hT
    refine (sub_vanishes (fixed_law_small ha hc) (fixed_law_small hb hc)).congr_left ?_
    intro i
    apply Eventually.of_forall
    intro ω
    have hp := ht i
    simp only [S,Pi.sub_apply,Function.comp_apply]
    field_simp
    ring
  have hm (i : ι) : AEMeasurable (S i) P := by
    have he : S i = fun ω => (Real.sqrt (T i))⁻¹ * (T i)^((1:ℝ)/3) *
        ((A i ω + m i) / (T i)^((1:ℝ)/3) - (B i ω + m i) / (T i)^((1:ℝ)/3)) := by
      funext ω
      have hp := ht i
      dsimp [S]
      field_simp
      ring
    rw [he]
    exact aemeasurable_const.mul ((ha i).aemeasurable.sub (hb i).aemeasurable)
  have hneg (i : ι) : HasLaw (fun ω => - N i ω) (gaussianReal 0 v) P := by
    simpa [N] using gaussianReal_const_mul (hn i) (-1)
  have he : (fun i ω => (Real.sqrt (T i))⁻¹ * D i ω) = fun i ω => S i ω - N i ω := by
    funext i ω
    dsimp [S,N]
    ring
  rw [he]
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (gaussian_constant_law hneg)
  · refine hs.congr_left (fun i => Eventually.of_forall fun ω => ?_)
    change S i ω = S i ω - N i ω - - N i ω
    ring
  · exact fun i => (hm i).sub (hn i).aemeasurable

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped NNReal ENNReal

noncomputable section
namespace Shocks

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

/-- Proposition 4.6 along any family of strictly positive times tending to infinity. -/
theorem proposition_4_6 (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    {θ : ℝ} (hθ : 0 < θ) {T : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hT : Tendsto T l atTop) (ht : ∀ i, 0 < T i) :
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * heightGap L G θ (T i) ω 0)
      l id (fun _ => Q) (gaussianReal 0 (4*θ).toNNReal) := by
  let H := fun i ω => horizonFlow (landscapeValue ∘ L) G ω (T i)
  let A := fun i ω => H i ω θ (-(θ*T i))
  let B := fun i ω => H i ω (-θ) (θ*T i)
  have : IsProbabilityMeasure (Q.map fun ω => G ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (hg 0).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (unitHeightLaw σ Q G) :=
    (Measure.isProbabilityMeasure_map_iff measurable_referenceHeight.aemeasurable).mpr inferInstance
  refine clt_from_marginals (A := A) (B := B) (D := fun i ω => heightGap L G θ (T i) ω 0)
    (m := fun i => T i*θ^2) (μ := unitHeightLaw σ Q G) (ν := unitHeightLaw σ Q G) hT ht
    (fun i => shifted_height_law hσ h hl hm hg hd ha hi θ (ht i)) ?_ ?_
  · intro i
    simpa only [neg_mul,neg_neg,neg_sq] using
      shifted_height_law hσ h hl hm hg hd ha hi (-θ) (ht i)
  · intro i
    rw [show (4*θ).toNNReal = (⟨4*θ,by positivity⟩ : ℝ≥0) from
      Subtype.ext (Real.coe_toNNReal _ (by positivity))]
    apply (equation_4_7 hσ h hl hm hg hd ha hi hθ (ht i)).congr
    apply Eventually.of_forall
    intro ω
    dsimp only [centeredContrast,A,B,H,heightGap]
    ring

end Shocks
end
