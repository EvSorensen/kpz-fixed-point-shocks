import Shocks.AddNoise

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def brownianMeasure : ProbabilityMeasure WienerPath := ⟨wiener,inferInstance⟩
def brownianPair : ProbabilityMeasure WienerPair := ⟨doubleWiener,inferInstance⟩

def sumWings (p : WienerPair × WienerPair) : WienerPair := p.2 + p.1
def sumWingLaw (a : ℝ) := ((radialPairLaw a).prod brownianPair).map sumWings

theorem freeWings_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T => ((stoppedLaw ha T).prod brownianPair).map (freeWings T))
      atTop (𝓝 (sumWingLaw a)) := by
  have hs : Continuous sumWings := continuous_snd.add continuous_fst
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (radialPairLaw a,brownianPair)).comp
    ((wingPair_limit ha).prodMk_nhds (tendsto_const_nhds (x := brownianPair)))
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hs).congr
  intro T
  apply ProbabilityMeasure.toMeasure_injective
  change (((stoppedLaw ha T).toMeasure.map (wingPair T)).prod doubleWiener).map sumWings =
    ((stoppedLaw ha T).toMeasure.prod doubleWiener).map (freeWings T)
  have he := Measure.map_prod_map (stoppedLaw ha T).toMeasure doubleWiener
    (measurable_wingPair T) measurable_id
  rw [Measure.map_id] at he
  rw [he,Measure.map_map hs.measurable ((measurable_wingPair T).prodMap measurable_id)]
  rfl

theorem clippedWings_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T => ((stoppedLaw ha T).prod brownianPair).map (clippedWings T))
      atTop (𝓝 (sumWingLaw a)) := by
  apply weak_of_stopped_pair
  intro n
  apply weak_transfer (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (freeWings_limit ha) (continuous_stopBoth n))
  intro A hA ε hε
  filter_upwards [edgeEvent_small ha n hε] with T h
  let P := (stoppedLaw ha T).toMeasure.prod doubleWiener
  have hp : IsProbabilityMeasure P := by unfold P; infer_instance
  let D := stopBoth n ⁻¹' A
  have hd : MeasurableSet D := (continuous_stopBoth n).measurable hA
  have he : (clippedWings T ⁻¹' D) ⊆ (freeWings T ⁻¹' D) ∪ (Prod.fst ⁻¹' edgeEvent n T) := by
    intro p hp'
    by_cases hh : p.1 ∈ edgeEvent n T
    · exact Or.inr hh
    exact Or.inl (show stopBoth n (freeWings T p) ∈ A by rw [← stopped_clipped_eq n T p hh]; exact hp')
  have hh : P.real (Prod.fst ⁻¹' edgeEvent n T) ≤ ε := by
    unfold P
    rw [Measure.real_def,measurePreserving_fst.measure_preimage
      (measurableSet_edgeEvent n T).nullMeasurableSet]
    exact h
  have hu (f : WienerPath × WienerPair → WienerPair) (hf : Measurable f) :
      ((((stoppedLaw ha T).prod brownianPair).map f).map (stopBoth n)).toMeasure.real A =
        P.real (f ⁻¹' D) := by
    rw [Measure.real_def,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (continuous_stopBoth n).measurable hA,Measure.map_apply hf hd]
    rfl
  rw [hu _ (measurable_clippedWings T),hu _ (measurable_freeWings T)]
  exact (measureReal_mono he).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hh))

theorem observedWings_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T => ((stoppedLaw ha T).prod brownianMeasure).map (observedWings T))
      atTop (𝓝 (sumWingLaw a)) := by
  apply (clippedWings_limit ha).congr
  intro T
  exact ProbabilityMeasure.toMeasure_injective (observedWings_law T _).symm

end Shocks
end
