import Shocks.RightWingLimit

/-! The centered open-system noise converges to two independent
radial processes, with both endpoints clipped as in Theorem 1.2. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

theorem reverse_stoppedLaw (ha : 0 < a) (ht : 0 < T) :
    (stoppedLaw ha T).map (reverseWindow T) = stoppedLaw ha T := by
  apply ProbabilityMeasure.toMeasure_injective
  have he : reverseWindow T ∘ stopAt T = reverseWindow T := funext (reverse_stopAt T)
  rw [stoppedLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_reverseWindow T) (stopAt_measurable T),he,
    tilted_reversal ha.le ht]

theorem markedLeft_limit (ha : 0 < a) :
    Tendsto (markedLeftLaw ha) atTop (𝓝 (radiusLaw a)) := by
  let F := fun T => rightWing T ∘ reverseWindow T
  have hf (T) : Measurable (F T) := (measurable_rightWing T).comp (measurable_reverseWindow T)
  have hh : Tendsto (fun T => (stoppedLaw ha T).map (F T)) atTop (𝓝 (radiusLaw a)) := by
    apply (rightWing_limit ha).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T ht
    apply ProbabilityMeasure.toMeasure_injective
    have he := congrArg ProbabilityMeasure.toMeasure (reverse_stoppedLaw ha ht)
    rw [ProbabilityMeasure.toMeasure_map] at he
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      show F T = rightWing T ∘ reverseWindow T from rfl,← Measure.map_map (measurable_rightWing T)
        (measurable_reverseWindow T),he]
  apply (weak_to_marked ha hf hh).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T ht
  apply ProbabilityMeasure.toMeasure_injective
  rw [sampleStopped,markedLeftLaw,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (hf T) (measurable_stoppedMark a T),recordSource_eq ha ht]
  exact Measure.map_congr (reverse_sample a T)

def radialPairLaw (a : ℝ) := (radiusLaw a).prod (radiusLaw a)

theorem markedPair_limit (ha : 0 < a) :
    Tendsto (fun T => (recordSource ha T).map (wingPair T ∘ markedPath a)) atTop
      (𝓝 (radialPairLaw a)) := by
  have h := (ProbabilityMeasure.continuous_prod.tendsto (radiusLaw a,radiusLaw a)).comp
    ((markedLeft_limit ha).prodMk_nhds (tendsto_const_nhds (x := radiusLaw a)))
  exact h.congr' ((eventually_gt_atTop (0:ℝ≥0)).mono fun T ht => (marked_product ha ht).symm)

theorem wingPair_limit (ha : 0 < a) :
    Tendsto (fun T => (stoppedLaw ha T).map (wingPair T)) atTop
      (𝓝 (radialPairLaw a)) := by
  apply weak_of_stopped_pair
  intro n
  let F := fun T => stopBoth n ∘ wingPair T
  let G := fun T => F T ∘ markedPath a
  have hf (T) : Measurable (F T) :=
    (continuous_stopBoth n).measurable.comp (measurable_wingPair T)
  have hg (T) : Measurable (G T) := (hf T).comp (measurable_markedPath a)
  have hh : Tendsto (fun T => (recordSource ha T).map (G T)) atTop
      (𝓝 ((radialPairLaw a).map (stopBoth n))) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (markedPair_limit ha) (continuous_stopBoth n)).congr
    intro T
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_stopBoth n).measurable
      ((measurable_wingPair T).comp (measurable_markedPath a))]
    rfl
  have he (T : ℝ≥0) (_ : 0 < T) : ∀ᵐ p ∂markedRecords a T,
      stoppedMark a T p ∉ edgeEvent n T → F T (stoppedMark a T p) = G T p := by
    refine ae_of_all _ fun p hp => Prod.ext ?_ ?_
    · exact congrArg (stopAt n) (stopAt_leftWing T (markedPath a p))
    exact stopAt_rightWing (w := markedPath a p) hp
  apply (weak_of_marked ha n hf hg he hh).congr
  intro T
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_stopBoth n).measurable
    (measurable_wingPair T)]
  rfl

end Shocks
end
