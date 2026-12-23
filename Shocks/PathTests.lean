import Shocks.PitmanHistory

/-! Positive-time cylinders determine measures on continuous paths. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

def pathTests : Set (Set WienerPath) :=
  {A | ∃ (S : Finset ℝ≥0) (B : ℝ≥0 → Set ℝ), (∀ t ∈ S, 0 < t) ∧
    (∀ t, MeasurableSet (B t)) ∧ A = {w | ∀ t ∈ S, w t ∈ B t}}

theorem pathTests_pi : IsPiSystem pathTests := by
  classical
  rintro _ ⟨S,B,hS,hB,rfl⟩ _ ⟨T,C,hT,hC,rfl⟩ _
  let D := fun t => (if t ∈ S then B t else univ) ∩ (if t ∈ T then C t else univ)
  refine ⟨S ∪ T,D,fun t ht => (Finset.mem_union.mp ht).elim (hS t) (hT t),?_,?_⟩
  · intro t
    unfold D
    split_ifs <;> exact MeasurableSet.inter (by first | exact hB t | exact MeasurableSet.univ)
      (by first | exact hC t | exact MeasurableSet.univ)
  ext w
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,D,Finset.mem_union]
  constructor
  · rintro ⟨h,k⟩ t _
    constructor
    · split <;> first | exact h t (by assumption) | exact mem_univ _
    · split <;> first | exact k t (by assumption) | exact mem_univ _
  · intro h
    exact ⟨fun t ht => by simpa [ht] using (h t (.inl ht)).1,
      fun t ht => by simpa [ht] using (h t (.inr ht)).2⟩

private theorem measurable_from_positive {Ω : Type*} [MeasurableSpace Ω] (f : Ω → WienerPath)
    (hm : ∀ t : ℝ≥0, 0 < t → Measurable (fun w => f w t)) : Measurable f := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_strictAnti_tendsto t
  exact measurable_of_tendsto_metrizable (fun i => hm (u i) ((show 0 ≤ t from zero_le).trans_lt (hu i)))
    (tendsto_pi_nhds.mpr fun w => ((f w).continuous.tendsto t).comp hu')

theorem pathTests_generate :
    (inferInstance : MeasurableSpace WienerPath) = MeasurableSpace.generateFrom pathTests := by
  apply le_antisymm
  · have hm (t : ℝ≥0) (ht : 0 < t) :
        Measurable[MeasurableSpace.generateFrom pathTests] (fun w : WienerPath => w t) := by
      intro B hB
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨{t},fun _ => B,by simpa using ht,fun _ => hB,by ext w; simp⟩
    have hi : Measurable[MeasurableSpace.generateFrom pathTests] (id : WienerPath → WienerPath) :=
      @measurable_from_positive _ (MeasurableSpace.generateFrom pathTests) id hm
    exact fun _ h => hi h
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨S,B,_,hB,rfl⟩
  simp only [ofPred_forall]
  exact MeasurableSet.biInter S.countable_toSet (fun t _ => ContinuousMap.measurable_eval t (hB t))

theorem pathLaw_ext {μ ν : Measure WienerPath} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (S : Finset ℝ≥0) (g : ℝ≥0 → ℝ → ℝ≥0∞),
      (∀ t ∈ S, 0 < t) → (∀ t, Measurable (g t)) →
      (∫⁻ w, historyWeight S g w ∂μ) = ∫⁻ w, historyWeight S g w ∂ν) : μ = ν := by
  classical
  apply ext_of_generate_finite pathTests pathTests_generate pathTests_pi _ (by simp)
  rintro A ⟨S,B,hS,hB,rfl⟩
  let g := fun t => (B t).indicator (fun _ => (1:ℝ≥0∞))
  have hm (t) : Measurable (g t) := measurable_const.indicator (hB t)
  have he : historyWeight S g =
      {w : WienerPath | ∀ t ∈ S, w t ∈ B t}.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext w
    simp only [historyWeight,g,indicator,Finset.prod_boole,mem_ofPred_eq]
  have ha : MeasurableSet {w : WienerPath | ∀ t ∈ S, w t ∈ B t} := by
    simp only [ofPred_forall]
    exact MeasurableSet.biInter S.countable_toSet fun t _ => ContinuousMap.measurable_eval t (hB t)
  simpa only [he,lintegral_indicator ha,setLIntegral_const,one_mul] using h S g hS hm

end Shocks
end
