import Shocks.HorizonProduct
import Shocks.MirrorLaw
import StationaryHorizon.Uniqueness

/-! Reflection determines the law of the left half of a sampled profile. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Cadlag PathLaws.Queues StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : Ω → ℝ → PinnedPath} {θ : ℝ}

omit [IsProbabilityMeasure Q] in
theorem nu_reverse (hg : ∀ d, Measurable (fun ω => G ω d))
    (ha : HorizonLaws Q G) (hθ : 0 < θ) :
    MeasurePreserving reversePair (nu Q G θ) (nu Q G θ) := by
  have hi := (ha.reflect.finite_unique ha (directions_strict hθ)).comp measurable_takePair
  have he : (takePair ∘ (fun ω i => reversePath (G ω (-(![-θ,θ] i))))) =
      reversePair ∘ horizonPair G θ := by
    funext ω
    simp only [Function.comp_apply,takePair,Matrix.cons_val_zero,Matrix.cons_val_one,neg_neg]
    rfl
  refine ⟨measurable_reversePair,?_⟩
  rw [nu,Measure.map_map measurable_reversePair (measurable_horizonPair hg θ),← he]
  exact hi.map_eq

theorem nu_crossing_sides (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) :
    MeasurePreserving (fun z => (leftMark z,rightMark z)) (crossingLaw θ (nu Q G θ))
      ((halfShockLaw θ).prod (halfShockLaw θ)) := by
  have : IsProbabilityMeasure (nu Q G θ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_horizonPair hg θ).aemeasurable).mpr inferInstance
  have := crossingLaw_probability hg hd ha hθ
  have hm : MeasurePreserving mirrorPair (nu Q G θ) (nu Q G θ) :=
    (nu_reverse hg ha hθ).comp (nu_spatial hg hd ha θ 1)
  have hr := crossingLaw_reverse hm
    ((nu_ordered hg hd ha hθ).mono fun z h => properGap_of_ordered hθ h) θ
  have hh := nu_crossing_product hg hd ha hθ
  let ρ := crossingLaw θ (nu Q G θ)
  have hl : IsProbabilityMeasure (ρ.map leftMark) :=
    (Measure.isProbabilityMeasure_map_iff measurable_leftMark.aemeasurable).mpr inferInstance
  have hp : MeasurePreserving (fun z => (leftMark z,rightMark z)) ρ
      ((ρ.map leftMark).prod (halfShockLaw θ)) :=
    ⟨measurable_leftMark.prodMk measurable_rightMark,hh⟩
  have he : ρ.map leftMark = halfShockLaw θ :=
    ((measurePreserving_snd.comp hp).comp hr).map_eq
  exact ⟨hp.measurable,hh.trans (congrArg (fun μ => μ.prod (halfShockLaw θ)) he)⟩

end Shocks
end
