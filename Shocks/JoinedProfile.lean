import Shocks.ScaleSum
import Shocks.RadialHalves
import Shocks.NoisyWingLimit

/-! Join the two scaled wings, and identify their limiting law on
continuous functions on the whole line. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def joinSides (p : WienerPair) : C(ℝ,ℝ) :=
  ⟨fun x => p.1 (-x).toNNReal + p.2 x.toNNReal - p.1 0,by fun_prop⟩

theorem continuous_joinSides : Continuous joinSides := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : WienerPair × ℝ => p.1.1 (-p.2).toNNReal +
    p.1.2 p.2.toNNReal - p.1.1 0)
  fun_prop

theorem joinSides_pathSides (f : C(ℝ,ℝ)) : joinSides (pathSides f) = f := by
  ext x
  change f (-(((-x).toNNReal):ℝ)) + f (x.toNNReal:ℝ) - f (-((0:ℝ≥0):ℝ)) = f x
  rcases le_total 0 x with h|h
  · simp [toNNReal_of_nonpos (neg_nonpos.mpr h),coe_toNNReal _ h]
  simp [toNNReal_of_nonpos h,coe_toNNReal _ (neg_nonneg.mpr h)]

def scaleBoth := Prod.map (unitScale 2) (unitScale 2)
def joinedProfile := joinSides ∘ scaleBoth

theorem continuous_unitScale (t : ℝ≥0) : Continuous (unitScale t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : WienerPath × ℝ≥0 => (√(t:ℝ))⁻¹ * p.1 (t*p.2))
  fun_prop

theorem continuous_joinedProfile : Continuous joinedProfile :=
  continuous_joinSides.comp ((continuous_unitScale 2).prodMap (continuous_unitScale 2))

theorem scaleBoth_law (θ : ℝ) :
    MeasurePreserving scaleBoth (sumWingLaw (√2*θ)).toMeasure
      ((halfShockLaw θ).prod (halfShockLaw θ)) := by
  let R := (radiusLaw (√2*θ)).toMeasure
  have hu := scaleSum_law θ
  have hv := ((hu.prod hu).comp (regroup_pairs wiener wiener R R)).comp
    (Measure.measurePreserving_swap (μ := R.prod R) (ν := doubleWiener))
  have hm : Measurable scaleBoth :=
    (continuous_unitScale 2).measurable.prodMap (continuous_unitScale 2).measurable
  have hs : Measurable sumWings := measurable_snd.add measurable_fst
  refine ⟨hm,?_⟩
  change (((R.prod R).prod doubleWiener).map sumWings).map scaleBoth = _
  rw [Measure.map_map hm hs]
  exact hv.map_eq

theorem joinedProfile_law {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {B : Ω → FourPaths} (hb : BrownianInputs Q B) (θ : ℝ) :
    (sumWingLaw (√2*θ)).toMeasure.map joinedProfile = Q.map (radialPath θ ∘ B) := by
  have hm : AEMeasurable (radialPath θ ∘ B) Q :=
    (measurable_radialPath θ).comp_aemeasurable (hb.indep.hasLaw_pi
      (fun i => hasLaw_map (hb.paths i).aemeasurable_and_zero_provider.1)).aemeasurable
  have he := (hb.radial_sides θ).map_eq
  rw [← AEMeasurable.map_map_of_aemeasurable continuous_pathSides.measurable.aemeasurable hm] at he
  rw [joinedProfile,← Measure.map_map continuous_joinSides.measurable (scaleBoth_law θ).measurable,
    (scaleBoth_law θ).map_eq,← he,Measure.map_map continuous_joinSides.measurable
      continuous_pathSides.measurable,show joinSides ∘ pathSides = id from funext joinSides_pathSides,
    Measure.map_id]

end Shocks
end
