import StationaryHorizon.LandscapeStationarity
import StationaryHorizon.MoveLaw
import StationaryHorizon.FixedDirection
import StationaryHorizon.Affine

/-! The one-point law along a characteristic by skew stationarity and scaling. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

def unitInput (a q : ℝ) := affinePath (q^2) q⁻¹ 0 (-(q*2*a))

theorem unitInput_law (ha : HorizonLaws Q G) (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    HasLaw (fun ω => unitInput a q (G ω a)) (Q.map fun ω => G ω 0) Q := by
  have hb := affine_brownian (B := fun ω => G ω a) (sq_pos_of_pos hq) (inv_pos.mpr hq)
    0 (-(q*2*a)) (ha.fixed_direction hd a).2
  rw [show q⁻¹^2*q^2*2 = 2 by field_simp,
    show q⁻¹*q^2*(2*a)+ -(q*2*a) = 2*0 by field_simp; ring] at hb
  have hU : Measurable (fun ω => unitInput a q (G ω a)) :=
    (measurable_affinePath _ _ _ _).comp (hg a)
  have hpin : MeasurableSet {p : C(ℝ, ℝ) | p 0 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  refine ⟨hU.aemeasurable, (MeasurableEmbedding.subtype_coe hpin).map_injective ?_⟩
  refine (Measure.map_map measurable_subtype_coe hU).trans (Eq.trans ?_
    (Measure.map_map measurable_subtype_coe (hg 0)).symm)
  exact (identDistrib_two_sided_brownian_with_drift_provider Q Q _ _ _ _ hb
    (ha.fixed_direction hd 0).2).map_eq

def unitSheet (a t : ℝ) (ht : 0 < t) :=
  let q := t^((1:ℝ)/3)
  rescaleSheet (q^2) q⁻¹ ∘ landscapeSheetShift t ht 0 (-(a*t))

theorem measurable_unitSheet (a t : ℝ) (ht : 0 < t) : Measurable (unitSheet a t ht) := by
  apply (measurable_rescaleSheet _ _).comp
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact (ContinuousMap.measurable_eval _).add measurable_const

omit [IsProbabilityMeasure Q] in
theorem unitSheet_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasLaw (unitSheet a t ht ∘ (continuumLandscapeSlab 0 t ht ∘ L)) σ.toMeasure Q := by
  have hdiag : ∀ x, σ.toMeasure.map (airySheet_diagonalShift x) = σ.toMeasure := by
    obtain ⟨_,_,hs⟩ := hσ
    exact hs.1
  have hs := slab_law h hl ht
  rw [sub_zero] at hs
  have hsh := landscapeSheetShift_scaled_law σ hdiag (sheet_symmetries hσ).1 t ht 0 (-(a*t))
  have hm : Measurable (landscapeSheetShift t ht 0 (-(a*t))) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    exact (ContinuousMap.measurable_eval _).add measurable_const
  refine HasLaw.comp ⟨(measurable_unitSheet a t ht).aemeasurable,?_⟩ hs
  unfold unitSheet
  dsimp only
  rw [← Measure.map_map (measurable_rescaleSheet _ _) hm]
  rw [← scaleSheet_eq ht,hsh,scaleSheet_eq ht,
    Measure.map_map (measurable_rescaleSheet _ _) (measurable_rescaleSheet _ _)]
  suffices rescaleSheet ((t^((1:ℝ)/3))^2) (t^((1:ℝ)/3))⁻¹ ∘
      rescaleSheet (t^(-(2:ℝ)/3)) (t^((1:ℝ)/3)) = id by rw [this, Measure.map_id]
  have hq : 0 < t^((1:ℝ)/3) := by positivity
  have hc : t^(-(2:ℝ)/3)*(t^((1:ℝ)/3))^2 = 1 := by
    rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
    norm_num
  funext f
  ext p
  change (t^((1:ℝ)/3))⁻¹ * (t^((1:ℝ)/3) *
    f (t^(-(2:ℝ)/3)*((t^((1:ℝ)/3))^2*p.1),t^(-(2:ℝ)/3)*((t^((1:ℝ)/3))^2*p.2))) = f p
  rw [← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul,← mul_assoc,hc,one_mul,← mul_assoc,hc,one_mul]

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

abbrev Input := C(ℝ × ℝ, ℝ) × PinnedPath

def referenceHeight (z : Input) := sheetHeight z.1 z.2 0

theorem measurable_referenceHeight : Measurable referenceHeight :=
  (measurable_sheetHeight (0 : Fin 1) 0).comp
    (measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd))

theorem normalize_score (T : C(ℝ × ℝ, ℝ)) (p : PinnedPath) (a : ℝ) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    let q := t^((1:ℝ)/3)
    unitInput a q p x + unitSheet a t ht T (x,0) =
      (p (q^2*x) + T (q^2*x,-(a*t)) + t*a^2)/q := by
  let q := t^((1:ℝ)/3)
  have hp : 0 < q := by unfold q; positivity
  change q⁻¹ * (p (q^2*x+0) - p 0) + -(q*2*a)*x +
    q⁻¹ * (T (q^2*x+0,q^2*0+ -(a*t)) +
      (2*(q^2*0-q^2*x)*(-(a*t)-0)+(-(a*t)-0)^2)/t) =
    (p (q^2*x) + T (q^2*x,-(a*t)) + t*a^2)/q
  rw [p.2, mul_zero, zero_add, add_zero]
  field_simp
  ring

theorem normalize_height {T : C(ℝ × ℝ, ℝ)} {p : PinnedPath} (hm : HasSheetMax T p)
    (a : ℝ) {t : ℝ} (ht : 0 < t) :
    let q := t^((1:ℝ)/3)
    referenceHeight (unitSheet a t ht T, unitInput a q p) =
      (sheetHeight T p (-(a*t)) + t*a^2) / q := by
  let q := t^((1:ℝ)/3)
  have hp : 0 < q := by unfold q; positivity
  obtain ⟨z,hz⟩ := hm (-(a*t))
  have he : q^2*(z/q^2) = z := by field_simp
  have eq (x : ℝ) := normalize_score T p a ht x
  dsimp only at eq
  change sheetHeight (unitSheet a t ht T) (unitInput a q p) 0 = _
  rw [sheetHeight_eq (z := z/q^2) (p := unitInput a q p) (L := unitSheet a t ht T)
    (x := 0) ?_,sheetHeight_eq hz,eq,he]
  intro y
  rw [eq,eq,he]
  exact div_le_div_of_nonneg_right (add_le_add_left (hz _) _) hp.le

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

def unitHeightLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (Q : Measure Ω) (G : Ω → ℝ → PinnedPath) :=
  (σ.toMeasure.prod (Q.map fun ω => G ω 0)).map referenceHeight

theorem shifted_height_law (hσ : IsAirySheet σ)
    (h : IsContinuumLandscapeLaw σ P) (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasLaw (fun ω => (horizonFlow (landscapeValue ∘ L) G ω t a (-(a*t)) + t*a^2) /
      t^((1:ℝ)/3)) (unitHeightLaw σ Q G) Q := by
  let T := continuumLandscapeSlab 0 t ht ∘ L
  have hind : IndepFun T G Q :=
    hi.comp (measurable_pi_apply (⟨t,ht⟩ : Ioi (0:ℝ))) measurable_id
  obtain ⟨_,_,_,hw⟩ := airySheet_invariance σ hσ (sub_pos.mpr ht)
    ((measurable_slab ht).comp hm) (slab_law h hl ht) hg hd ha hind
  let q := t^((1:ℝ)/3)
  have hq : 0 < q := by unfold q; positivity
  let F := unitSheet a t ht ∘ T
  let B := fun ω => unitInput a q (G ω a)
  have hf : HasLaw F σ.toMeasure Q := unitSheet_law hσ h hl a ht
  have hb : HasLaw B (Q.map fun ω => G ω 0) Q := unitInput_law ha hg hd a hq
  have hfb : IndepFun F B Q := hind.comp (measurable_unitSheet a t ht)
    ((measurable_affinePath _ _ _ _).comp (measurable_pi_apply a))
  have hj := hfb.hasLaw_prod hf hb
  have hx : HasLaw (fun ω => referenceHeight (F ω,B ω)) (unitHeightLaw σ Q G) Q :=
    (hasLaw_map (P := σ.toMeasure.prod (Q.map fun ω => G ω 0)) measurable_referenceHeight.aemeasurable).comp hj
  apply hx.congr
  filter_upwards [hw] with ω hω
  have he := evolve_sheet (landscapeValue_eq (L ω) ht) (hω a).1 (-(a*t))
  exact ((normalize_height (hω a).1 a ht).trans (congrArg
    (fun r => (r + t*a^2)/q) he.symm)).symm

end Shocks
end
