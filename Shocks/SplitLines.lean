import Shocks.FreshRight
import Shocks.TripleRestart
import Shocks.PitmanDrift

/-! Standardized past and future of the two independent input lines. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology Real
open scoped NNReal
noncomputable section
namespace Shocks

def pathSides (p : C(ℝ,ℝ)) := (leftSide p,rightSide p)

theorem continuous_pathSides : Continuous pathSides :=
  continuous_leftSide.prodMk continuous_rightSide

theorem pathSides_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ,ℝ)} (hm : Measurable B) (hb : IsTwoSidedBrownianReal B P) :
    MeasurePreserving (pathSides ∘ B) P doubleWiener := by
  obtain ⟨hp,hn,hi⟩ := hb
  have h := continuous_pathSides.measurable.comp hm
  have h₁ := wiener_of_brownian h.fst hn
  have h₂ := wiener_of_brownian h.snd hp
  have hind : IndepFun (leftSide ∘ B) (rightSide ∘ B) P := by
    have he := hi.symm
    unfold IndepFun Kernel.IndepFun at he ⊢
    simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
      Function.comp_def] at he ⊢
    exact he
  refine ⟨h,?_⟩
  exact (hind.map_prod_eq_prod_map_map h.fst.aemeasurable h.snd.aemeasurable).trans
    (congrArg₂ Measure.prod h₁.map_eq h₂.map_eq)

def centerLine (a : ℝ) (p : PinnedPath) : C(ℝ,ℝ) :=
  (√2)⁻¹ • (p.val - linearDriftPath (2*a))

theorem measurable_centerLine (a : ℝ) : Measurable (centerLine a) := by
  unfold centerLine
  fun_prop

def splitLines (a b : ℝ) (p : PinnedPath × PinnedPath) : WienerPair × WienerPair :=
  ((leftSide (centerLine a p.1),leftSide (centerLine b p.2)),
    (rightSide (centerLine a p.1),rightSide (centerLine b p.2)))

theorem splitLines_law {μ ν : Measure PinnedPath} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : is_two_sided_brownian_with_drift Subtype.val μ 2 (2*a))
    (hb : is_two_sided_brownian_with_drift Subtype.val ν 2 (2*b)) :
    MeasurePreserving (splitLines a b) (μ.prod ν) (doubleWiener.prod doubleWiener) := by
  have h₁ := pathSides_law (measurable_centerLine a) ha.2
  have h₂ := pathSides_law (measurable_centerLine b) hb.2
  exact (regroup_pairs wiener wiener wiener wiener).comp (h₁.prod h₂)

end Shocks
end
