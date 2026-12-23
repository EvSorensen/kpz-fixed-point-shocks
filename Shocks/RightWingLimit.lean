import Shocks.MarkTransfer
import Shocks.ReversedWing
import Shocks.CompactWindows

/-! Convergence of the right wing under the open-system tilt. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def radiusLaw (a : ℝ) : ProbabilityMeasure WienerPath :=
  ⟨tripleWiener.map (driftRadius a),
    (Measure.isProbabilityMeasure_map_iff (measurable_driftRadius a).aemeasurable).mpr inferInstance⟩

def markedLeftLaw (ha : 0 < a) (T : ℝ≥0) :=
  (recordSource ha T).map (leftWing T ∘ markedPath a)

def wingPair (T : ℝ≥0) (w : WienerPath) := (leftWing T w,rightWing T w)

theorem measurable_wingPair (T : ℝ≥0) : Measurable (wingPair T) :=
  (measurable_leftWing T).prodMk (measurable_rightWing T)

theorem marked_product (ha : 0 < a) (ht : 0 < T) :
    (recordSource ha T).map (wingPair T ∘ markedPath a) =
      (markedLeftLaw ha T).prod (radiusLaw a) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (recordSource ha T).toMeasure.map (wingPair T ∘ markedPath a) =
    ((recordSource ha T).toMeasure.map (leftWing T ∘ markedPath a)).prod
      (tripleWiener.map (driftRadius a))
  rw [recordSource_eq ha ht]
  exact marked_wings_law ha ht

theorem marked_right (ha : 0 < a) (ht : 0 < T) :
    (recordSource ha T).map (rightWing T ∘ markedPath a) = radiusLaw a := by
  have he := congrArg (fun P : ProbabilityMeasure (WienerPath × WienerPath) =>
    P.toMeasure.map Prod.snd) (marked_product ha ht)
  have hm := (measurable_wingPair T).comp (measurable_markedPath a)
  change ((recordSource ha T).toMeasure.map (wingPair T ∘ markedPath a)).map Prod.snd =
    ((markedLeftLaw ha T).toMeasure.prod (radiusLaw a).toMeasure).map Prod.snd at he
  rw [Measure.map_map measurable_snd hm,measurePreserving_snd.map_eq] at he
  exact ProbabilityMeasure.toMeasure_injective he

theorem stopAt_rightWing {K : ℝ≥0} {w : WienerPath}
    (h : stopAt T w ∉ edgeEvent K T) :
    stopAt K (rightWing T (stopAt T w)) = stopAt K (rightWing T w) := by
  have ht : K ≤ T - firstMax T w := by
    rw [← firstMax_stopAt T w]
    exact le_of_not_gt fun he => h (Or.inr he)
  have hh := (le_tsub_iff_left (firstMax_spec T w).1).mp ht
  rw [rightWing,firstMax_stopAt,rightWing]
  ext u
  have hu : firstMax T w + min u K ≤ T :=
    (add_le_add le_rfl (min_le_right _ _)).trans hh
  simp only [stopAt,afterTime,ContinuousMap.neg_apply,ContinuousMap.coe_mk,
    min_eq_left hu,min_eq_left (firstMax_spec T w).1]

theorem stopAt_leftWing (T : ℝ≥0) (w : WienerPath) :
    leftWing T (stopAt T w) = leftWing T w := by
  rw [leftWing,firstMax_stopAt,leftWing]
  ext u
  have hh := (firstMax_spec T w).1
  have hu : firstMax T w - u ≤ T := le_trans tsub_le_self hh
  simp [backward,stopAt,min_eq_left hh,min_eq_left hu]

theorem rightWing_limit (ha : 0 < a) :
    Tendsto (fun T => (stoppedLaw ha T).map (rightWing T)) atTop (𝓝 (radiusLaw a)) := by
  apply weak_of_stopped
  intro n
  let F := fun T => stopAt n ∘ rightWing T
  let G := fun T => F T ∘ markedPath a
  have hf (T) : Measurable (F T) := (stopAt_measurable _).comp (measurable_rightWing T)
  have hg (T) : Measurable (G T) := (hf T).comp (measurable_markedPath a)
  have hh : Tendsto (fun T => (recordSource ha T).map (G T)) atTop
      (𝓝 ((radiusLaw a).map (stopAt n))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T ht
    rw [← marked_right ha ht]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (stopAt_measurable _)
      ((measurable_rightWing T).comp (measurable_markedPath a))]
    rfl
  have he (T : ℝ≥0) (_ : 0 < T) : ∀ᵐ p ∂markedRecords a T,
      stoppedMark a T p ∉ edgeEvent n T → F T (stoppedMark a T p) = G T p :=
    ae_of_all _ fun p hp => stopAt_rightWing (w := markedPath a p) hp
  apply (weak_of_marked ha n hf hg he hh).congr
  intro T
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (stopAt_measurable _)
    (measurable_rightWing T)]
  rfl

end Shocks
end
