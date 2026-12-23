import Shocks.LinearScaling

/-! The two tilted heights as translated parabolic suprema of one section. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

def sectionPath (T : Sheet) : C(ℝ,ℝ) :=
  ⟨fun x => T (x,0) + x^2,by fun_prop⟩

theorem measurable_sectionPath : Measurable sectionPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (ContinuousMap.measurable_eval _).add measurable_const

def peak (u : ℝ) (f : C(ℝ,ℝ)) := sSup (range fun y => f (y+u) - y^2)

theorem measurable_peak (u : ℝ) : Measurable (peak u) :=
  measurable_variational_value (F := fun f : C(ℝ,ℝ) => fun y => f (y+u) - y^2)
    fun _ => (continuous_eval_const _).sub continuous_const

theorem cube_root_cube {t : ℝ} (ht : 0 < t) : (t^((1:ℝ)/3))^3 = t := by
  rw [← Real.rpow_mul_natCast ht.le]
  norm_num

theorem tilted_section (T : Sheet) (a : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    let q := t^((1:ℝ)/3)
    tiltedSheet a t ht T (y,0) = sectionPath (unitSheet 0 t ht T) (y+a*q) - y^2 := by
  let q := t^((1:ℝ)/3)
  have hp : 0 < q := by unfold q; positivity
  have hq : q^3 = t := cube_root_cube ht
  have he : q^2*(y+a*q) = q^2*y+a*t := by rw [← hq]; ring
  rw [tilted_score]
  change (2*a*(q^2*y+a*t) + T (q^2*y+a*t,q^2*0) - 2*a*(q^2*0) - a^2*t) / q =
    q⁻¹ * (T (q^2*(y+a*q)+0,q^2*0+ -(0*t)) +
      (2*(q^2*0-q^2*(y+a*q))*(-(0*t)-0)+(-(0*t)-0)^2)/t) + (y+a*q)^2 - y^2
  rw [he]
  simp only [zero_mul,mul_zero,neg_zero,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
  rw [← hq]
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField}

theorem linear_peak (a : ℝ) {t : ℝ} (ht : 0 < t) {g : LandscapeField}
    {C : ℝ} (hb : GlobalParabolicBound (landscapeValue g) C) :
    let q := t^((1:ℝ)/3)
    (flow (landscapeValue g) 0 t (path (linearProfile a)) 0 - a^2*t)/q =
      peak (a*q) (sectionPath (unitSheet 0 t ht (continuumLandscapeSlab 0 t ht g))) := by
  have he := tilted_max a ht hb 0
  simp only [mul_zero,sub_zero,tilted_section] at he
  exact he.symm

def sectionLaw (σ : ProbabilityMeasure Sheet) := σ.toMeasure.map sectionPath

def peakGap (u : ℝ) (f : C(ℝ,ℝ)) := peak u f - peak (-u) f

/-- The finite-time height difference is a functional of a single path.
The two parabolas are centered at opposite points at distance θ times
the cube root of time from the origin. -/
theorem linear_gap_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    let q := t^((1:ℝ)/3)
    HasLaw (fun ω => q⁻¹ * difference (landscapeValue (L ω))
      (linearProfile (-θ)) (linearProfile θ) t 0)
      ((sectionLaw σ).map (peakGap (θ*q))) Q := by
  let q := t^((1:ℝ)/3)
  have hx := (hasLaw_map measurable_sectionPath.aemeasurable).comp (unitSheet_law hσ h hl 0 ht)
  have hm : Measurable (peakGap (θ*q)) := (measurable_peak _).sub (measurable_peak _)
  have hv := (hasLaw_map hm.aemeasurable).comp hx
  apply hv.congr
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  rw [← hl.map_eq] at hc
  filter_upwards [ae_of_ae_map hl.aemeasurable hc] with ω hb
  have he := linear_peak (-θ) ht hb
  simp only [neg_mul,neg_sq] at he
  simp only [Function.comp_apply,peakGap,difference,q,← linear_peak θ ht hb,← he]
  ring


def translatePath (u : ℝ) (f : C(ℝ,ℝ)) : C(ℝ,ℝ) := ⟨fun x => f (x+u),by fun_prop⟩

theorem measurable_translatePath (u : ℝ) : Measurable (translatePath u) :=
  ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (x+u)

theorem section_stationary (hσ : IsAirySheet σ) (u : ℝ) :
    MeasurePreserving (translatePath u) (sectionLaw σ) (sectionLaw σ) := by
  have hdiag : ∀ x, σ.toMeasure.map (airySheet_diagonalShift x) = σ.toMeasure := by
    obtain ⟨_,_,hs⟩ := hσ
    exact hs.1
  have hsh := landscapeSheetShift_scaled_law σ hdiag (sheet_symmetries hσ).1 1 one_pos u 0
  have he : rescaleSheet 1 1 = id := by
    funext T
    ext p
    simp [rescaleSheet]
  simp only [scaleSheet_eq one_pos,Real.one_rpow,he,Measure.map_id] at hsh
  have hm : Measurable (landscapeSheetShift 1 one_pos u 0) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    exact (ContinuousMap.measurable_eval _).add measurable_const
  have hf : translatePath u ∘ sectionPath = sectionPath ∘ landscapeSheetShift 1 one_pos u 0 := by
    funext T
    ext x
    simp [translatePath,sectionPath,landscapeSheetShift]
    ring
  refine ⟨measurable_translatePath u,?_⟩
  rw [sectionLaw,Measure.map_map (measurable_translatePath u) measurable_sectionPath,hf,
    ← Measure.map_map measurable_sectionPath hm,hsh]

theorem peak_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P) (u : ℝ) :
    HasLaw (peak u) (σ.toMeasure.map fun T => path (flat T) 0) (sectionLaw σ) := by
  have hm : Measurable (fun T => path (flat T) 0) :=
    (((continuous_eval_const 0).comp continuous_path).measurable.comp measurable_flat)
  have he : HasLaw (peak 0) (σ.toMeasure.map fun T => path (flat T) 0) (sectionLaw σ) := by
    refine ⟨(measurable_peak _).aemeasurable,?_⟩
    rw [sectionLaw,Measure.map_map (measurable_peak _) measurable_sectionPath]
    apply Measure.map_congr
    filter_upwards [flat_value hσ h 0] with T hv
    simp only [Function.comp_apply,peak,sectionPath,ContinuousMap.coe_mk,add_zero,
      add_sub_cancel_right,hv]
  apply (he.comp (section_stationary hσ u).hasLaw).congr
  exact .of_forall fun f => by simp [peak,translatePath]

theorem peakGap_law (hσ : IsAirySheet σ) (u : ℝ) :
    (sectionLaw σ).map (peakGap u) =
    (sectionLaw σ).map (fun f => peak (2*u) f - peak 0 f) := by
  have hm : Measurable (fun f => peak (2*u) f - peak 0 f) :=
    (measurable_peak _).sub (measurable_peak _)
  have he : peakGap u = (fun f => peak (2*u) f - peak 0 f) ∘ translatePath (-u) := by
    funext f
    simp only [peakGap,Function.comp_apply,peak,translatePath,ContinuousMap.coe_mk,add_zero,
      show ∀ y : ℝ, y+2*u+ -u = y+u from fun y => by ring]
  rw [he,← Measure.map_map hm (measurable_translatePath _),(section_stationary hσ (-u)).map_eq]

end Shocks
end
