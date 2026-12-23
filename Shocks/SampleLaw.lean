import Shocks.LevelWindow
import Shocks.CrossingLaw

/-! Pull the sampling measure back to an arbitrary realization of the
stationary pair, retaining access to its Brownian inputs. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology Function
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → InitialPair} {ν : Measure InitialPair} {θ : ℝ}

def samplePoint (Z : Ω → InitialPair) :=
  (fun p : InitialPair × ℝ => levelPoint p.1 p.2) ∘ (fun p : Ω × ℝ => (Z p.1,p.2))
def samplePair (Z : Ω → InitialPair) :=
  (fun p : InitialPair × ℝ => levelPair p.1 p.2) ∘ (fun p : Ω × ℝ => (Z p.1,p.2))

abbrev sampleLaw (θ : ℝ) (P : Measure Ω) (Z : Ω → InitialPair) :=
  levelWindow P (samplePoint Z) (ENNReal.ofReal (4*θ))⁻¹

theorem measurable_samplePoint (hz : Measurable Z) : Measurable (samplePoint Z) := by
  unfold samplePoint
  exact measurable_levelPoint.comp ((hz.comp measurable_fst).prodMk measurable_snd)

theorem measurable_samplePair (hz : Measurable Z) : Measurable (samplePair Z) := by
  unfold samplePair
  exact measurable_levelPair.comp ((hz.comp measurable_fst).prodMk measurable_snd)

theorem samplePair_law (θ : ℝ) (hz : MeasurePreserving Z P ν) :
    MeasurePreserving (samplePair Z) (sampleLaw θ P Z) (crossingLaw θ ν) := by
  let f := Prod.map Z (id : ℝ → ℝ)
  have hf : MeasurePreserving f (P.prod volume) (ν.prod volume) :=
    hz.prod (MeasurePreserving.id volume)
  have he : samplePoint Z ⁻¹' Ico 0 1 = f ⁻¹' unitLevels := by
    ext p
    change samplePoint Z p ∈ Ico (0:ℝ) 1 ↔ ⌊samplePoint Z p⌋ = 0
    rw [Int.floor_eq_iff]
    simp
  refine ⟨measurable_samplePair hz.measurable,?_⟩
  ext A ha
  have hm := measurable_levelPair ha
  rw [Measure.map_apply (measurable_samplePair hz.measurable) ha,sampleLaw,levelWindow,
    Measure.smul_apply,Measure.restrict_apply ((measurable_samplePair hz.measurable) ha),
    crossingLaw,Measure.smul_apply,shockIntensity,Measure.map_apply measurable_levelPair ha,
    Measure.restrict_apply hm,← hf.measure_preimage (hm.inter measurableSet_unitLevels).nullMeasurableSet,
    preimage_inter,he]
  rfl

theorem sampleLaw_probability (hz : MeasurePreserving Z P ν)
    [IsProbabilityMeasure (crossingLaw θ ν)] : IsProbabilityMeasure (sampleLaw θ P Z) := by
  have h := samplePair_law θ hz
  exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mp
    (by rw [h.map_eq]; infer_instance)

/-- Sample a crossing in an augmented realization. The two observables
of the recentered pair are independent if the right one admits a
continuous representation by fresh increments at the cut. -/
theorem crossingLaw_product {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [TopologicalSpace E] [TopologicalSpace F] [BorelSpace (E × F)] [HasOuterApproxClosed (E × F)]
    (hz : MeasurePreserving Z P ν) [IsProbabilityMeasure (crossingLaw θ ν)]
    (hg : ∀ᵐ ω ∂P, ProperGap (Z ω))
    {U : InitialPair → E} {V : InitialPair → F} (hu : Measurable U) (hv : Measurable V)
    {X : ℝ → Ω → E} {Y : ℝ → Ω → F}
    (hx : Measurable (uncurry X)) (hy : Measurable (uncurry Y))
    (cx : ∀ ω, Continuous fun t => X t ω) (cy : ∀ ω, Continuous fun t => Y t ω)
    {ρ : Measure F} [IsProbabilityMeasure ρ] (hl : ∀ t, HasLaw (Y t) ρ P)
    (hi : ∀ s u t, s ≤ u → u ≤ t → IndepFun
      (fun ω => (X t ω,gapAt (Z ω) u - gapAt (Z ω) s)) (Y t) P)
    (he : ∀ᵐ p ∂sampleLaw θ P Z,
      U (samplePair Z p) = X (samplePoint Z p) p.1 ∧
      V (samplePair Z p) = Y (samplePoint Z p) p.1) :
    (crossingLaw θ ν).map (fun z => (U z,V z)) = ((crossingLaw θ ν).map U).prod ρ := by
  let G := fun t ω => gapAt (Z ω) t
  have hm (t : ℝ) : Measurable (G t) :=
    ((ContinuousMap.measurable_eval _).comp hz.measurable.snd).sub
      ((ContinuousMap.measurable_eval _).comp hz.measurable.fst)
  have hG : ∀ᵐ ω ∂P, ∀ a t, t ≤ samplePoint Z (ω,a) ↔ G t ω ≤ a :=
    hg.mono fun ω h a t => h.point_iff a t
  have hP : IsProbabilityMeasure (levelWindow P (samplePoint Z) (ENNReal.ofReal (4*θ))⁻¹) :=
    sampleLaw_probability (θ := θ) hz
  have h := levelWindow_product (measurable_samplePoint hz.measurable) hG
    (ENNReal.ofReal (4*θ))⁻¹ hx hy cx cy hm hl hi
  have hs := samplePair_law θ hz
  rw [← hs.map_eq,Measure.map_map (hu.prodMk hv) hs.measurable,Measure.map_map hu hs.measurable]
  refine (Measure.map_congr (he.mono fun p hp => Prod.ext hp.1 hp.2)).trans (h.trans ?_)
  exact congrArg (fun μ => μ.prod ρ) (Measure.map_congr (he.mono fun p hp => hp.1.symm))

end Shocks
end
