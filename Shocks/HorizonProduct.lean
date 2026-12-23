import Shocks.QueueProduct

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Cadlag PathLaws.Queues StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : Ω → ℝ → PinnedPath} {θ : ℝ}

theorem directions_strict (hθ : 0 < θ) : StrictMono (![ -θ, θ ] : Fin 2 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [neg_lt_self hθ]

def takePair (p : Fin 2 → PinnedPath) : InitialPair := ((p 0).val,(p 1).val)

theorem measurable_takePair : Measurable takePair :=
  (measurable_subtype_coe.comp (measurable_pi_apply 0)).prodMk
    (measurable_subtype_coe.comp (measurable_pi_apply 1))

theorem nu_crossing_product (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) :
    (crossingLaw θ (nu Q G θ)).map (fun z => (leftMark z,rightMark z)) =
      ((crossingLaw θ (nu Q G θ)).map leftMark).prod (halfShockLaw θ) := by
  have := crossingLaw_probability hg hd ha hθ
  obtain ⟨μ,hμ,hw,hl⟩ := ha 2 _ (directions_strict hθ)
  let _ (i : Fin 2) := hμ i
  have hf := measurePreserving_piFinTwo μ
  have hx : MeasurePreserving queuePair ((μ 0).prod (μ 1)) (nu Q G θ) := by
    refine ⟨measurable_queuePair,?_⟩
    have he : (Measure.pi μ).map (takePair ∘ horizon 2) = nu Q G θ := by
      rw [← Measure.map_map measurable_takePair (measurable_horizon 2)]
      change (profileLaw μ).map takePair = _
      rw [← hl.map_eq,AEMeasurable.map_map_of_aemeasurable measurable_takePair.aemeasurable hl.aemeasurable]
      rfl
    rw [← hf.map_eq,Measure.map_map measurable_queuePair hf.measurable]
    exact he
  exact queue_crossing_product hθ (hw 0) (hw 1) hx
    ((nu_ordered hg hd ha hθ).mono fun z h => properGap_of_ordered hθ h)

end Shocks
end
