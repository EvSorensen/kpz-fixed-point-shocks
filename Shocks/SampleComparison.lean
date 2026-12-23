import Shocks.TiltMixture
import Shocks.TiltReversal
import Shocks.WeakWindows

/-! The unmarked branch has probability equal to the reciprocal of
the normalizer. This controls the error uniformly over events. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def recordSource (ha : 0 < a) (T : ℝ≥0) : ProbabilityMeasure (WienerPath × ℝ) :=
  ⟨if 0 < T then markedRecords a T else wiener.prod (Measure.dirac 0), by
    split
    · exact markedRecords_probability ha (by assumption)
    · infer_instance⟩

theorem recordSource_eq (ha : 0 < a) (ht : 0 < T) :
    (recordSource ha T).toMeasure = markedRecords a T := ite_eq_left ht

def stoppedLaw (ha : 0 < a) (T : ℝ≥0) := (tiltedDriver ha.le T).map (stopAt T)

def sampleStopped (ha : 0 < a) (T : ℝ≥0) :=
  (recordSource ha T).map (stoppedMark a T)

theorem stopped_mixture (ha : 0 < a) (ht : 0 < T) (A : Set WienerPath) :
    (stoppedLaw ha T).toMeasure.real A =
      ((wiener.map (stopAt T ∘ slopePath a)).real A +
        (2*a*meanMax a T) * (sampleStopped ha T).toMeasure.real A) / tiltMass a T := by
  have hm := meanMax_pos ha ht
  have hi : IsProbabilityMeasure (wiener.map (stopAt T ∘ slopePath a)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((stopAt_measurable T).comp (measurable_slopePath a)).aemeasurable).mpr inferInstance
  have he : (sampleStopped ha T).toMeasure = (markedRecords a T).map (stoppedMark a T) := by
    rw [sampleStopped,ProbabilityMeasure.toMeasure_map,recordSource_eq ha ht]
  rw [stoppedLaw,Measure.real_def,ProbabilityMeasure.toMeasure_map,tiltedDriver_eq ha.le ht,
    Measure.map_smul _ (stopAt_measurable T).aemeasurable,rawTilt_mixture ha ht,← he,
    Measure.smul_apply,smul_eq_mul,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (tiltMass_pos ha.le ht).le,
    ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*a*meanMax a T),div_eq_inv_mul]
  rfl

theorem stopped_error (ha : 0 < a) (ht : 0 < T) (A : Set WienerPath) :
    |(stoppedLaw ha T).toMeasure.real A - (sampleStopped ha T).toMeasure.real A| ≤
      (tiltMass a T)⁻¹ := by
  let p := wiener.map (stopAt T ∘ slopePath a)
  have hi : IsProbabilityMeasure p :=
    (Measure.isProbabilityMeasure_map_iff
      ((stopAt_measurable T).comp (measurable_slopePath a)).aemeasurable).mpr inferInstance
  have hm := tiltMass_pos ha.le ht
  rw [stopped_mixture ha ht,div_sub' hm.ne',abs_div,abs_of_pos hm,
    ← one_div,div_le_div_iff_of_pos_right hm,tiltMass]
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : (sampleStopped ha T).toMeasure.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ (sampleStopped ha T).toMeasure.real A := measureReal_nonneg
  unfold p at h₁ h₃
  apply abs_le.mpr
  constructor <;> linarith

theorem tiltMass_inv_limit (ha : 0 < a) :
    Tendsto (fun T : ℝ≥0 => (tiltMass a T)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ≥0 => (T:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  apply Tendsto.inv_tendsto_atTop
  apply tendsto_atTop_mono' atTop _ (ht.const_mul_atTop (show 0 < 2*a*a by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T hT
  unfold tiltMass
  nlinarith [mul_le_mul_of_nonneg_left (meanMax_lower ha.le hT) ha.le]

end Shocks
end
