import Shocks.OpenProfile

/-! The open-system limit. The input product measure realizes an
independent pair (Z,B). Its first coordinate has the density proved
in openNoise_density, and the second is standard Brownian motion.
The limiting law is exactly the one of Theorem 1.1. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ}

theorem openProfile_map (ha : 0 < a) (T : ℝ≥0) :
    ((openNoise ha.le T).prod brownianMeasure).map (openProfile T) =
      (((stoppedLaw ha T).prod brownianMeasure).map (observedWings T)).map joinedProfile := by
  let U := fun w : WienerPath => stopAt T (-w)
  have hm : Measurable U := (stopAt_measurable T).comp measurable_neg
  have he : (openNoise ha.le T).toMeasure.map U = (stoppedLaw ha T).toMeasure := by
    rw [openNoise,ProbabilityMeasure.toMeasure_map,Measure.map_map hm measurable_neg,
      stoppedLaw,ProbabilityMeasure.toMeasure_map]
    have h : U ∘ (fun w => -w) = stopAt T := by funext w; simp [U]
    rw [h]
  have hp := Measure.map_prod_map (openNoise ha.le T).toMeasure wiener hm measurable_id
  rw [Measure.map_id,he] at hp
  apply ProbabilityMeasure.toMeasure_injective
  change ((openNoise ha.le T).toMeasure.prod wiener).map (openProfile T) =
    (((stoppedLaw ha T).toMeasure.prod wiener).map (observedWings T)).map joinedProfile
  rw [hp,Measure.map_map (measurable_observedWings T) (hm.prodMap measurable_id),
    Measure.map_map continuous_joinedProfile.measurable
      ((measurable_observedWings T).comp (hm.prodMap measurable_id))]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : Ω → FourPaths} {θ : ℝ}

def radialLaw (hb : BrownianInputs Q B) (θ : ℝ) : ProbabilityMeasure C(ℝ,ℝ) :=
  ⟨Q.map (radialPath θ ∘ B), (Measure.isProbabilityMeasure_map_iff
    ((measurable_radialPath θ).comp_aemeasurable (hb.indep.hasLaw_pi
      (fun i => hasLaw_map (hb.paths i).aemeasurable_and_zero_provider.1)).aemeasurable)).mpr
    inferInstance⟩

theorem openDrift_pos (hθ : 0 < θ) : 0 < √2*θ := by positivity

/-- Theorem 1.2. The first minimum has asymptotically uniform
location, and the full profile seen from that minimum converges in
law in C(ℝ,ℝ) with its compact-open topology. See openProfile_eval
for the explicit formula including constant extension. -/
theorem theorem_1_2 (hθ : 0 < θ) (hb : BrownianInputs Q B) :
    Tendsto (fun T => (openNoise (openDrift_pos hθ).le T).map (minFraction T))
      atTop (𝓝 uniformInterval) ∧
    Tendsto (fun T => ((openNoise (openDrift_pos hθ).le T).prod brownianMeasure).map
      (openProfile T)) atTop (𝓝 (radialLaw hb θ)) := by
  refine ⟨theorem_1_2_location hθ,?_⟩
  have he : (sumWingLaw (√2*θ)).map joinedProfile = radialLaw hb θ :=
    ProbabilityMeasure.toMeasure_injective (joinedProfile_law hb θ)
  rw [← he]
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (observedWings_limit (openDrift_pos hθ)) continuous_joinedProfile).congr
      fun T => (openProfile_map (openDrift_pos hθ) T).symm

end Shocks
end
