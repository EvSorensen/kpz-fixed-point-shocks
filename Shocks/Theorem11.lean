import Shocks.HorizonSides
import Shocks.RadialHalves
import Shocks.SingleStationary
import StationaryHorizon.Construction

/-! The invariant law seen from a shock. We identify the sampled
maximum as a two-sided Brownian motion plus the independent norm
of three Brownian motions with drift on one axis. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Measure Ξ} [IsProbabilityMeasure R]
    {θ t : ℝ} {B : Ξ → FourPaths}

theorem maxPath_sides {z : InitialPair} (hz : z ∈ orderedPairs θ) :
    pathSides (maxPath z) = (leftMark z,rightMark z) := by
  obtain ⟨⟨p,q⟩,⟨⟨⟨_,_⟩,hm⟩,hp,hq⟩,rfl⟩ := hz
  change path p 0 = 0 at hp
  change path q 0 = 0 at hq
  apply Prod.ext
  · ext u
    have h : path q (-u) - path p (-u) ≤ path q 0 - path p 0 :=
      hm (neg_nonpos.mpr u.2)
    exact max_eq_left (show path q (-u) ≤ path p (-u) by linarith)
  · ext u
    have h : path q 0 - path p 0 ≤ path q u - path p u := hm u.2
    exact max_eq_right (show path p u ≤ path q u by linarith)

/-- Identification of the normalized level-sampling construction.
Both laws are measures on continuous functions on the whole real line. -/
theorem crossingLaw_radial {G : Ω → ℝ → PinnedPath}
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) (hb : BrownianInputs R B) :
    (crossingLaw θ (nu Q G θ)).map maxPath = R.map (radialPath θ ∘ B) := by
  have hs := nu_crossing_sides hg hd ha hθ
  have he := hb.radial_sides θ
  have hm : AEMeasurable (radialPath θ ∘ B) R :=
    (measurable_radialPath θ).comp_aemeasurable (hb.indep.hasLaw_pi
      (fun i => hasLaw_map (hb.paths i).aemeasurable_and_zero_provider.1)).aemeasurable
  apply pathSides_embedding.map_injective
  rw [Measure.map_map continuous_pathSides.measurable measurable_maxPath,
    AEMeasurable.map_map_of_aemeasurable continuous_pathSides.measurable.aemeasurable hm]
  exact (Measure.map_congr ((crossingLaw_support hg hd ha hθ).mono
    fun z hz => maxPath_sides hz.1)).trans (hs.map_eq.trans he.map_eq.symm)

/-- Theorem 1.1. At each fixed positive time the shock is almost surely
unique, and recentering the evolved profile there preserves the law.
The initial profile may be realized on a different space from the four
Brownian inputs, and independence of the forward slabs suffices. -/
theorem theorem_1_1 {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {F : Ω → C(ℝ,ℝ)} (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    (hθ : 0 < θ) (ht : 0 < t) (hb : BrownianInputs R B)
    (hf : IdentDistrib F (radialPath θ ∘ B) Q R)
    (hi : IndepFun (forwardSheets ∘ L) F Q) :
    SingleStationary L F Q (Q.map F) t := by
  obtain ⟨S,G,hS,hg,hd,ha⟩ := cadlag_horizon_exists
  exact stationary_of_crossingLaw hp hl hθ ht ⟨hf.aemeasurable_fst,rfl⟩ hi hg hd ha
    ((crossingLaw_radial hg hd ha hθ hb).trans hf.map_eq.symm)

end Shocks
end
