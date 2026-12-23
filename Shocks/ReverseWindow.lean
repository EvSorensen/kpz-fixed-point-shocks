import Shocks.RecordProduct
import StationaryHorizon.CellRadius
import StationaryHorizon.BrownianSplit
import StationaryHorizon.RowArray

/-! Time reversal on one finite Brownian window. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def reverseWindow (T : ℝ≥0) (w : WienerPath) := -backward T w

theorem measurable_reverseWindow (T : ℝ≥0) : Measurable (reverseWindow T) :=
  (continuous_backward.measurable.comp (measurable_const.prodMk measurable_id)).neg

theorem record_reverseWindow (T : ℝ≥0) (w : WienerPath) :
    recordValue (reverseWindow T w) T = recordValue w T - w T := by
  apply le_antisymm
  · apply (recordValue_le _ _ _).mpr
    intro u _
    change -(w T - w (T-u)) ≤ _
    linarith [le_recordValue w (show T-u ≤ T from tsub_le_self)]
  obtain ⟨s,hs,he⟩ := Shocks.recordValue_attained w T
  have h := le_recordValue (reverseWindow T w) (show T-s ≤ T from tsub_le_self)
  change -(w T - w (T-(T-s))) ≤ _ at h
  rw [tsub_tsub_cancel_of_le hs,he] at h
  linarith

theorem pitman_reverseWindow (T : ℝ≥0) {w : WienerPath} (hw : w 0 = 0) :
    pitmanPath (reverseWindow T w) T = pitmanPath w T := by
  change 2 * recordValue (reverseWindow T w) T - -(w T - w (T-T)) = 2*recordValue w T-w T
  rw [record_reverseWindow,tsub_self,hw]
  ring

theorem reverse_increment (T : ℝ≥0) (w : C(ℝ,ℝ)) :
    reverseWindow T (forwardIncrementHalfPath 0 w) =
      stopAt T (-(reversedIncrementHalfPath T w)) := by
  ext u
  change -((forwardIncrementHalfPath 0 w) T - (forwardIncrementHalfPath 0 w) (T-u)) =
    -(reversedIncrementHalfPath T w (min u T))
  simp only [forwardIncrementHalfPath_apply,reversedIncrementHalfPath_apply,zero_add]
  have h : ((T-u:ℝ≥0):ℝ) = T - (min u T:ℝ≥0) := by
    rcases le_total u T with h|h
    · rw [min_eq_left h,NNReal.coe_sub h]
    rw [min_eq_right h,tsub_eq_zero_of_le h,NNReal.coe_zero,sub_self]
  rw [h]
  ring

theorem reverseWindow_law (T : ℝ≥0) :
    wiener.map (reverseWindow T) = wiener.map (stopAt T) := by
  obtain ⟨μ,hμ,hb⟩ := standard_row_exists
  have hf : MeasurePreserving (forwardIncrementHalfPath 0) μ wiener := by
    refine wiener_of_brownian ?_ (hb.independent_increment_half_paths 0).1
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    simp only [forwardIncrementHalfPath_apply]
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hr : MeasurePreserving (reversedIncrementHalfPath T) μ wiener := by
    refine wiener_of_brownian ?_ (hb.independent_increment_half_paths T).2.1
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    simp only [reversedIncrementHalfPath_apply]
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hn := wiener_neg_law.comp hr
  calc
    _ = (μ.map (forwardIncrementHalfPath 0)).map (reverseWindow T) := by rw [hf.map_eq]
    _ = (μ.map ((fun z => -z) ∘ reversedIncrementHalfPath T)).map (stopAt T) := by
      rw [Measure.map_map (measurable_reverseWindow T) hf.measurable,
        Measure.map_map (stopAt_measurable T) hn.measurable]
      exact congrArg (Measure.map · μ) (funext (reverse_increment T))
    _ = _ := by rw [hn.map_eq]

end Shocks
end
