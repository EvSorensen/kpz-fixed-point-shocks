import Shocks.ReverseWindow
import Shocks.Fraction

/-! Reversal of a tilted path stopped at the right endpoint. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

theorem rawTilt_map (a : ℝ) (T : ℝ≥0) {f : WienerPath → WienerPath} (hf : Measurable f)
    (he : ∀ᵐ w ∂wiener, pitmanPath (f w) T = pitmanPath w T) :
    (rawTilt a T).map f =
      (wiener.map f).withDensity (fun w => tiltWeight T a (pitmanPath w T)) := by
  let g := fun w => tiltWeight T a (pitmanPath w T)
  have hg : Measurable g := (measurable_tiltWeight T a).comp
    ((ContinuousMap.measurable_eval T).comp continuous_pitmanPath.measurable)
  ext A hA
  rw [Measure.map_apply hf hA,rawTilt,withDensity_apply _ (hf hA),
    withDensity_apply _ hA,Measure.restrict_map hf hA,lintegral_map hg hf]
  exact lintegral_congr_ae ((ae_restrict_of_ae he).mono fun w h =>
    congrArg (tiltWeight T a) h.symm)

theorem rawTilt_reversal (a : ℝ) (T : ℝ≥0) :
    (rawTilt a T).map (reverseWindow T) = (rawTilt a T).map (stopAt T) := by
  have hz : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  rw [rawTilt_map a T (measurable_reverseWindow T) (hz.mono fun w h => pitman_reverseWindow T h),
    rawTilt_map a T (stopAt_measurable T)
      (ae_of_all _ fun w => pitman_congr _ _ (stopAt_before w T) (le_refl T)),reverseWindow_law]

theorem tilted_reversal (ha : 0 ≤ a) (ht : 0 < T) :
    (tiltedDriver ha T).toMeasure.map (reverseWindow T) =
      (tiltedDriver ha T).toMeasure.map (stopAt T) := by
  rw [tiltedDriver_eq ha ht,Measure.map_smul _ (measurable_reverseWindow T).aemeasurable,
    Measure.map_smul _ (stopAt_measurable T).aemeasurable,rawTilt_reversal]

end Shocks
end
