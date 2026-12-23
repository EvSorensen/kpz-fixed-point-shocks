import Shocks.PitmanKernel
import Shocks.RecordJointLaw

/-! The one-step transition below a fixed Pitman barrier, starting
from a specified driving coordinate and transformed height. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {T : ℝ≥0} {r u x R : ℝ}

theorem nextPitman_lt (r u x m R : ℝ) :
    nextPitman r u x m < R ↔ r - R < x ∧ m < (R-u+x)/2 := by
  unfold nextPitman
  rw [sub_lt_iff_lt_add,← lt_div_iff₀' (by norm_num : (0:ℝ) < 2),max_lt_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem barrier_density (T : ℝ≥0) (u x R : ℝ) :
    gaussianPDF (2*((R-u+x)/2)) T x = gaussianPDF u T R := by
  unfold gaussianPDF gaussianPDFReal
  rw [show (x-2*((R-u+x)/2))^2 = (R-u)^2 by ring]

theorem pitman_step_density (ht : 0 < T) (hu : u ≤ r) (hx : x ∈ Ioo (r-R) (R-u)) :
    gaussianPDF 0 T x * unitUniform {v | nextPitman r u x (recordModel T x v) < R} +
      gaussianPDF u T R = gaussianPDF 0 T x := by
  have ha : 0 ≤ (R-u+x)/2 := by linarith [hx.1]
  have hb : x < (R-u+x)/2 := by linarith [hx.2]
  have he : {v | nextPitman r u x (recordModel T x v) < R} =
      {v | recordModel T x v < (R-u+x)/2} := by
    ext v
    exact (nextPitman_lt _ _ _ _ _).trans (and_iff_right hx.1)
  rw [he,uniform_recordModel ht ha hb,← barrier_density T u x R]
  exact reflected_density_sum T ha hb

theorem pitman_step_range {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1)
    (he : nextPitman r u x (recordModel T x v) < R) :
    x ∈ Ioo (r-R) (R-u) := by
  obtain ⟨h₁,h₂⟩ := (nextPitman_lt _ _ _ _ _).mp he
  have hx := (le_max_right _ _).trans (recordModel_ge T x hv)
  exact ⟨h₁,by linarith⟩

def stepRegion (s : Set ℝ) (r u R : ℝ) := s ∩ Ioo (r+u-R) R

def stepEvent (s : Set ℝ) (r u R : ℝ) : Set (ℝ × ℝ) :=
  {p | u+p.1 ∈ s ∧ nextPitman r u p.1 p.2 < R}

theorem measurableSet_stepEvent {s : Set ℝ} (hs : MeasurableSet s) (r u R : ℝ) :
    MeasurableSet (stepEvent s r u R) := by
  unfold stepEvent
  have hm : Measurable (fun p : ℝ × ℝ => nextPitman r u p.1 p.2) := by
    unfold nextPitman
    fun_prop
  exact ((show Measurable (fun p : ℝ × ℝ => u+p.1) by fun_prop) hs).inter
    (measurableSet_lt hm measurable_const)

theorem pitman_step_sample (ht : 0 < T) (hu : u ≤ r) {s : Set ℝ} (hs : MeasurableSet s)
    (R : ℝ) :
    ((gaussianReal 0 T).prod unitUniform) (recordSample T ⁻¹' stepEvent s r u R) =
      ∫⁻ x in (fun x => u+x) ⁻¹' stepRegion s r u R,
        gaussianPDF 0 T x - gaussianPDF u T R := by
  let A := recordSample T ⁻¹' stepEvent s r u R
  let C := (fun x => u+x) ⁻¹' stepRegion s r u R
  have hm : MeasurableSet A := measurable_recordSample T (measurableSet_stepEvent hs _ _ _)
  have hc : MeasurableSet C :=
    (show Measurable (fun x => u+x) by fun_prop) (hs.inter measurableSet_Ioo)
  let f := fun x => unitUniform (Prod.mk x ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_left hm
  rw [Measure.prod_apply hm,gaussianReal_of_var_ne_zero 0 ht.ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    ← lintegral_indicator hc]
  apply lintegral_congr
  intro x
  change gaussianPDF 0 T x * f x = _
  by_cases hx : x ∈ C
  · have ⟨hxs,hx₁,hx₂⟩ : u+x ∈ s ∧ r+u-R < u+x ∧ u+x < R := hx
    have he : Prod.mk x ⁻¹' A = {v | nextPitman r u x (recordModel T x v) < R} := by
      ext v
      exact and_iff_right hxs
    have hy : x ∈ Ioo (r-R) (R-u) := ⟨by linarith,by linarith⟩
    rw [indicator_of_mem hx,show f x = _ from congrArg unitUniform he]
    exact (Eq.trans (congrArg (fun z => z - gaussianPDF u T R)
      (pitman_step_density ht hu hy).symm)
      (ENNReal.add_sub_cancel_right (by unfold gaussianPDF; finiteness))).symm
  · have hz : f x = 0 := by
      change volume.restrict (Ioc (0:ℝ) 1) (Prod.mk x ⁻¹' A) = 0
      rw [Measure.restrict_apply (measurable_prodMk_left hm)]
      suffices Prod.mk x ⁻¹' A ∩ Ioc 0 1 = ∅ by rw [this,measure_empty]
      apply eq_empty_of_forall_notMem
      rintro v ⟨⟨hs',hv⟩,hv'⟩
      have hy := pitman_step_range (T := T) (x := x) (u := u) (r := r) (R := R) hv' hv
      exact hx ⟨hs',show r+u-R < u+x by linarith [hy.1],show u+x < R by linarith [hy.2]⟩
    rw [hz,mul_zero,indicator_of_notMem hx]

theorem pitman_step_law (ht : 0 < T) (hu : u ≤ r) {s : Set ℝ} (hs : MeasurableSet s)
    (R : ℝ) :
    wiener {w : WienerPath | u + w T ∈ s ∧ nextPitman r u (w T) (recordValue w T) < R} =
      ∫⁻ v in stepRegion s r u R, gaussianPDF u T v - gaussianPDF u T R := by
  refine ((wiener_record_law ht).measure_mem_eq (measurableSet_stepEvent hs r u R)).trans ?_
  rw [pitman_step_sample ht hu hs]
  have hm : Measurable (fun v => gaussianPDF u T v - gaussianPDF u T R) :=
    (measurable_gaussianPDF u T).sub measurable_const
  rw [← (measurePreserving_add_left (volume : Measure ℝ) u).setLIntegral_comp_preimage
    (show MeasurableSet (stepRegion s r u R) from hs.inter measurableSet_Ioo) hm]
  simp only [gaussianPDF,gaussianPDFReal,add_sub_cancel_left,sub_zero]

end Shocks
end
