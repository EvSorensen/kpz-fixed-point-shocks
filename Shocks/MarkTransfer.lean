import Shocks.EdgeBounds

/-! Transfer a weak limit from a mark to a stopped-path observable.
The two observables only have to agree away from the boundary. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {a : ℝ} {μ : ProbabilityMeasure E}
    {F : ℝ≥0 → WienerPath → E} {G : ℝ≥0 → WienerPath × ℝ → E}

theorem weak_of_marked (ha : 0 < a) (K : ℝ≥0)
    (hf : ∀ T, Measurable (F T)) (hg : ∀ T, Measurable (G T))
    (he : ∀ T, 0 < T → ∀ᵐ p ∂markedRecords a T, stoppedMark a T p ∉ edgeEvent K T →
      F T (stoppedMark a T p) = G T p)
    (h : Tendsto (fun T => (recordSource ha T).map (G T)) atTop (𝓝 μ)) :
    Tendsto (fun T => (stoppedLaw ha T).map (F T)) atTop (𝓝 μ) := by
  apply weak_transfer h
  intro A hA ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ≥0),sampled_edge_small ha K (half_pos hε),
    (tiltMass_inv_limit ha).eventually (gt_mem_nhds (half_pos hε))] with T ht hk hm
  have hp := measurable_stoppedMark a T
  have hc : ∀ᵐ p ∂(recordSource ha T).toMeasure, stoppedMark a T p ∉ edgeEvent K T →
      F T (stoppedMark a T p) = G T p := by rw [recordSource_eq ha ht]; exact he T ht
  have hu : stoppedMark a T ⁻¹' (F T ⁻¹' A) ≤ᵐ[(recordSource ha T).toMeasure]
      G T ⁻¹' A ∪ stoppedMark a T ⁻¹' edgeEvent K T := by
    filter_upwards [hc] with p h'
    intro h₁
    by_cases hy : stoppedMark a T p ∈ edgeEvent K T
    · exact Or.inr hy
    exact Or.inl (show G T p ∈ A by rw [← h' hy]; exact h₁)
  have h₁ : (recordSource ha T).toMeasure.real (stoppedMark a T ⁻¹' (F T ⁻¹' A)) ≤
      (recordSource ha T).toMeasure.real (G T ⁻¹' A) +
        (recordSource ha T).toMeasure.real (stoppedMark a T ⁻¹' edgeEvent K T) :=
    le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu))
      (measureReal_union_le _ _)
  have heq (B : Set WienerPath) (hb : MeasurableSet B) :
      (recordSource ha T).toMeasure.real (stoppedMark a T ⁻¹' B) =
        (sampleStopped ha T).toMeasure.real B := by
    rw [sampleStopped,Measure.real_def,Measure.real_def,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hp hb]
  rw [heq _ ((hf T) hA),heq _ (measurableSet_edgeEvent K T)] at h₁
  have h₂ := (abs_le.mp (stopped_error ha ht (F T ⁻¹' A))).2
  simp only [Measure.real_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply (hf T) hA,
    Measure.map_apply (hg T) hA]
  simp only [Measure.real_def] at h₁ h₂ hk
  linarith

theorem weak_to_marked (ha : 0 < a) (hf : ∀ T, Measurable (F T))
    (h : Tendsto (fun T => (stoppedLaw ha T).map (F T)) atTop (𝓝 μ)) :
    Tendsto (fun T => (sampleStopped ha T).map (F T)) atTop (𝓝 μ) := by
  apply weak_transfer h
  intro A hA ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ≥0),
    (tiltMass_inv_limit ha).eventually (gt_mem_nhds hε)] with T ht hm
  have h₂ := (abs_le.mp (stopped_error ha ht (F T ⁻¹' A))).1
  simp only [Measure.real_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply (hf T) hA]
  simp only [Measure.real_def] at h₂
  linarith

end Shocks
end
