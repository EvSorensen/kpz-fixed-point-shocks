import Shocks.Transition
import Shocks.JointFluctuations

/-! The tilted linear fixed point, in units of a single Airy sheet. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

def linearData (a : ℝ) : C(ℝ,ℝ) := ⟨fun x => 2*a*x,by fun_prop⟩

theorem linear_slopes (a : ℝ) : Slopes (linearData a) (2*a) := by
  intro l hl
  have h : ∀ᶠ x in l, x ≠ 0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · exact (eventually_gt_atTop 0).mono fun _ hx => hx.ne'
    · exact (eventually_lt_atBot 0).mono fun _ hx => hx.ne
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with x hx
  exact (mul_div_cancel_right₀ (2*a) hx).symm

def linearProfile (a : ℝ) := pack (linearData a)
  ((linear_slopes a).admissible (linearData a).continuous)

theorem linear_X {θ : ℝ} (hθ : 0 < θ) : (linearProfile (-θ),linearProfile θ) ∈ X θ := by
  refine ⟨⟨?_,linear_slopes θ⟩,?_⟩
  · rw [← mul_neg]
    exact linear_slopes (-θ)
  intro x y hxy
  change 2*θ*x - 2*(-θ)*x ≤ 2*θ*y - 2*(-θ)*y
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField}

def tiltedSheet (a t : ℝ) (ht : 0 < t) :=
  let q := t^((1:ℝ)/3)
  rescaleSheet (q^2) q⁻¹ ∘ landscapeSheetShift t ht (a*t) 0

theorem tiltedSheet_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasLaw (tiltedSheet a t ht ∘ (continuumLandscapeSlab 0 t ht ∘ L)) σ.toMeasure Q := by
  have hdiag : ∀ x, σ.toMeasure.map (airySheet_diagonalShift x) = σ.toMeasure := by
    obtain ⟨_,_,hs⟩ := hσ
    exact hs.1
  have hs := slab_law h hl ht
  have hm : Measurable (landscapeSheetShift t ht (a*t) 0) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    exact (ContinuousMap.measurable_eval _).add measurable_const
  have hsh := landscapeSheetShift_scaled_law σ hdiag (sheet_symmetries hσ).1 t ht (a*t) 0
  rw [sub_zero,← scaleSheet_eq ht] at hs
  have hzero := unitSheet_law hσ h hl 0 ht
  rw [Function.comp_def] at hzero
  have he : tiltedSheet a t ht = unitSheet 0 t ht ∘ landscapeSheetShift t ht (a*t) 0 := by
    funext T
    ext p
    simp [tiltedSheet,unitSheet,rescaleSheet,landscapeSheetShift]
  rw [he,Function.comp_assoc]
  have hS := HasLaw.comp (show HasLaw (landscapeSheetShift t ht (a*t) 0)
      (σ.toMeasure.map (continuumLandscapeScaleSheet t ht))
      (σ.toMeasure.map (continuumLandscapeScaleSheet t ht)) from ⟨hm.aemeasurable,hsh⟩) hs
  apply HasLaw.comp _ hS
  have hx := (hasLaw_map (P := σ.toMeasure.map (continuumLandscapeScaleSheet t ht))
    (measurable_unitSheet 0 t ht).aemeasurable).comp hs
  exact ⟨(measurable_unitSheet 0 t ht).aemeasurable,hx.map_eq.symm.trans hzero.map_eq⟩

def flat : Sheet → CFP := Function.uncurry step ∘ fun T => (T,constantProfile 0)

theorem measurable_flat : Measurable flat := by
  have hm : Measurable (fun T : Sheet => (T,constantProfile 0)) :=
    measurable_id.prodMk measurable_const
  exact measurable_step.comp hm

theorem unit_slab (h : IsContinuumLandscapeLaw σ P) :
    HasLaw (continuumLandscapeSlab 0 1 one_pos) σ.toMeasure P.toMeasure := by
  have hu := slab_law h (show HasLaw id P.toMeasure P.toMeasure from
    ⟨measurable_id.aemeasurable,Measure.map_id⟩) (zero_lt_one : (0:ℝ) < 1)
  have he : rescaleSheet 1 1 = id := by
    funext T
    ext p
    simp [rescaleSheet]
  simpa only [sub_zero,Real.one_rpow,he,Measure.map_id,Function.comp_id] using hu

theorem flat_slopes (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P) :
    ∀ᵐ T ∂σ.toMeasure, Slopes (path (flat T)) 0 := by
  have hu := unit_slab h
  rw [← hu.map_eq]
  apply (ae_map_iff hu.aemeasurable (measurable_flat (measurableSet_tails id 0))).mpr
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  filter_upwards [hc] with g hg
  change Slopes (path (step (continuumLandscapeSlab 0 1 one_pos g) (constantProfile 0))) 0
  rw [step_eq hg one_pos]
  have h₀ : Slopes (path (constantProfile 0)) 0 := by
    intro l _
    change Tendsto (fun x : ℝ => (0:ℝ) / x) l (𝓝 0)
    simp only [zero_div]
    exact tendsto_const_nhds
  exact h₀.flow (path _).continuous hg (landscape_slice_continuous g 0) one_pos

theorem flat_value (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P) (x : ℝ) :
    ∀ᵐ T ∂σ.toMeasure, path (flat T) x = sSup (range fun y => T (y,x)) := by
  have hu := unit_slab h
  have hm := measurable_variational_value (F := fun T : Sheet => fun y => T (y,x))
    (fun y => continuous_eval_const _)
  rw [← hu.map_eq]
  apply (ae_map_iff hu.aemeasurable (measurableSet_eq_fun
    (((continuous_eval_const x).comp continuous_path).measurable.comp measurable_flat) hm)).mpr
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  filter_upwards [hc] with g hg
  change path (step (continuumLandscapeSlab 0 1 one_pos g) (constantProfile 0)) x =
    sSup (range fun y => continuumLandscapeSlab 0 1 one_pos g (y,x))
  rw [step_eq hg one_pos]
  change flow (landscapeValue g) 0 1 (path (constantProfile 0)) x = _
  rw [flow_eq_score_sup (flow_regular hg (landscape_slice_continuous g 0) one_pos
    (constantProfile 0)).2]
  simp only [landscapeValue_eq g one_pos,show ∀ y, path (constantProfile 0) y = 0 from fun _ => rfl,zero_add]

theorem tilted_score (T : Sheet) (a : ℝ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    let q := t^((1:ℝ)/3)
    tiltedSheet a t ht T (y,x) =
      (2*a*(q^2*y+a*t) + T (q^2*y+a*t,q^2*x) - 2*a*(q^2*x) - a^2*t) / q := by
  let q := t^((1:ℝ)/3)
  have hp : 0 < q := by unfold q; positivity
  change q⁻¹ * (T (q^2*y+a*t,q^2*x+0) +
      (2*(q^2*x-q^2*y)*(0-a*t)+(0-a*t)^2)/t) =
    (2*a*(q^2*y+a*t) + T (q^2*y+a*t,q^2*x) - 2*a*(q^2*x) - a^2*t) / q
  rw [add_zero]
  field_simp
  ring

theorem tilted_max (a : ℝ) {t : ℝ} (ht : 0 < t) {g : LandscapeField}
    {C : ℝ} (hb : GlobalParabolicBound (landscapeValue g) C) (x : ℝ) :
    let q := t^((1:ℝ)/3)
    sSup (range fun y => tiltedSheet a t ht (continuumLandscapeSlab 0 t ht g) (y,x)) =
      (flow (landscapeValue g) 0 t (path (linearProfile a)) (q^2*x) -
        2*a*(q^2*x) - a^2*t) / q := by
  let q := t^((1:ℝ)/3)
  have hp : 0 < q := by unfold q; positivity
  obtain ⟨⟨z,hz⟩,hu⟩ := (flow_regular hb (landscape_slice_continuous g 0)
    ht (linearProfile a)).2.spec (q^2*x)
  have he (y : ℝ) := tilted_score (continuumLandscapeSlab 0 t ht g) a ht x y
  dsimp only at he
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(z-a*t)/q^2,?_⟩
    dsimp only
    rw [he,show q^2*((z-a*t)/q^2)+a*t = z by field_simp; ring]
    rw [landscapeValue_eq g ht] at hz
    rw [← hz]
    rfl
  · rintro _ ⟨y,rfl⟩
    dsimp only
    rw [he]
    apply div_le_div_of_nonneg_right _ hp.le
    have h := hu (q^2*y+a*t)
    rw [landscapeValue_eq g ht] at h
    exact sub_le_sub (sub_le_sub h le_rfl) le_rfl


/-- Flat-data case of Lemma 5.2, simultaneously in the observation point. -/
theorem linear_scaling (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    let q := t^((1:ℝ)/3)
    ∃ F : Ω → CFP, HasLaw F (σ.toMeasure.map flat) Q ∧
      ∀ᵐ ω ∂Q, ∀ x, path (F ω) x =
        (flow (landscapeValue (L ω)) 0 t (path (linearProfile a)) (q^2*x) -
        2*a*(q^2*x) - a^2*t) / q := by
  let q := t^((1:ℝ)/3)
  let T := tiltedSheet a t ht ∘ (continuumLandscapeSlab 0 t ht ∘ L)
  have hT : HasLaw T σ.toMeasure Q := tiltedSheet_law hσ h hl a ht
  refine ⟨flat ∘ T,(hasLaw_map measurable_flat.aemeasurable).comp hT,?_⟩
  have he (r : ℚ) : ∀ᵐ ω ∂Q, path (flat (T ω)) r =
      sSup (range fun y => T ω (y,r)) := by
    have hv := flat_value hσ h r
    rw [← hT.map_eq] at hv
    exact ae_of_ae_map hT.aemeasurable hv
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  rw [← hl.map_eq] at hc
  filter_upwards [ae_of_ae_map hl.aemeasurable hc,ae_all_iff.mpr he] with ω hb hw
  have hF := (flow_regular hb (landscape_slice_continuous (L ω) 0) ht (linearProfile a)).1
  let f := fun x => (flow (landscapeValue (L ω)) 0 t (path (linearProfile a)) (q^2*x) -
        2*a*(q^2*x) - a^2*t) / q
  suffices h : ⇑(path (flat (T ω))) = f from congrFun h
  refine Rat.denseRange_cast.equalizer (path (flat (T ω))).continuous ?_ ?_
  · exact (((hF.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_const.mul continuous_id))).sub continuous_const).div_const _
  · funext r
    exact (hw r).trans (tilted_max a ht hb r)

end Shocks
end
