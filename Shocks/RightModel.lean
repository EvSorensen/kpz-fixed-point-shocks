import Shocks.SplitLines

/-! Identify the law of the upper line restarted at contact
using the sum and difference of independent Brownian increments. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology Real
open scoped NNReal
noncomputable section
namespace Shocks

def halfShock (θ : ℝ) (p : WienerPath × WienerTriple) := p.1 + driftRadius (2*θ) p.2
def halfShockLaw (θ : ℝ) := (wiener.prod tripleWiener).map (halfShock θ)

theorem measurable_halfShock (θ : ℝ) : Measurable (halfShock θ) :=
  measurable_fst.add ((measurable_driftRadius _).comp measurable_snd)

instance (θ : ℝ) : IsProbabilityMeasure (halfShockLaw θ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_halfShock θ).aemeasurable).mpr inferInstance

def rightModel (θ : ℝ) (p : WienerPair) : WienerPath :=
  wienerLine (√2/2) (√2/2) p + pitmanPath (slopePath (2*θ) (wienerLine (-(√2/2)) (√2/2) p))

theorem measurable_rightModel (θ : ℝ) : Measurable (rightModel θ) :=
  (wienerLine_measurable _ _).add (continuous_pitmanPath.measurable.comp
    ((measurable_slopePath _).comp (wienerLine_measurable _ _)))

theorem rightModel_law (θ : ℝ) :
    MeasurePreserving (rightModel θ) doubleWiener (halfShockLaw θ) := by
  have he : (√2/2)^2 + (√2/2)^2 = 1 := by
    rw [div_pow,sq_sqrt (by norm_num)]
    norm_num
  have hr := wiener_rotation he (c := -(√2/2)) (d := √2/2) (by rw [neg_sq,he]) (by ring)
  let K := wiener.map (pitmanPath ∘ slopePath (2*θ))
  have hp : MeasurePreserving (pitmanPath ∘ slopePath (2*θ)) wiener K :=
    ⟨continuous_pitmanPath.measurable.comp (measurable_slopePath _),rfl⟩
  have hb : MeasurePreserving (driftRadius (2*θ)) tripleWiener K :=
    ⟨measurable_driftRadius _,(pitman_with_drift _).map_eq.symm⟩
  have h₁ := ((MeasurePreserving.id wiener).prod hp).comp hr
  have h₂ := (MeasurePreserving.id wiener).prod hb
  let f := fun p : WienerPair => p.1 + p.2
  have hm : Measurable f := measurable_fst.add measurable_snd
  refine ⟨measurable_rightModel θ,?_⟩
  exact (Measure.map_map hm h₁.measurable).symm.trans
    ((congrArg (Measure.map f) (h₁.map_eq.trans h₂.map_eq.symm)).trans
      (Measure.map_map hm h₂.measurable))

theorem rightModel_eq (θ : ℝ) (p : PinnedPath × PinnedPath) :
    rightModel θ (splitLines (-θ) θ p).2 = rightProfile (rightSide p.1.val,rightSide p.2.val) := by
  unfold rightModel rightProfile
  congr 1
  · ext t
    change √2/2 * ((√2)⁻¹ * (p.1 t - 2*(-θ)*t)) +
      √2/2 * ((√2)⁻¹ * (p.2 t - 2*θ*t)) = 1/2 * (p.1 t + p.2 t)
    field_simp
    ring
  apply congrArg pitmanPath
  ext t
  change -(√2/2) * ((√2)⁻¹ * (p.1 t - 2*(-θ)*t)) +
    √2/2 * ((√2)⁻¹ * (p.2 t - 2*θ*t)) + 2*θ*t = 1/2 * (p.2 t - p.1 t)
  field_simp
  ring

end Shocks
end
