import Shocks.EndBorel
import Shocks.SpeedSlopes

open MeasureTheory ProbabilityTheory Set Filter PathLaws.DL PathLaws.DL.Draft StationaryHorizon Topology

noncomputable section
namespace Shocks

variable {P : ProbabilityMeasure LandscapeField} {μ : Measure CFP} [IsProbabilityMeasure μ]

theorem InvariantPinned.ordered_ends (hi : InvariantPinned P μ) (hp : IsDirectedLandscapeLaw P) :
    HasOrderedEnds μ := by
  obtain ⟨Q,hQ,hh⟩ := stationary_past hp hi
  have hL := hh.fieldLaw.measurePreserving measurable_restore
  have hr := ((flip_preserving hp).comp hL).quasiMeasurePreserving.ae (ray_event hp)
  have ht := hL.quasiMeasurePreserving.ae (lineSlopes_ae hp)
  have h₀ := hh.profile_law 0
  unfold HasOrderedEnds
  rw [← h₀.map_eq]
  apply (ae_map_iff h₀.aemeasurable measurableSet_ordered_ends).mpr
  filter_upwards [hh.coherent hp,hh.directed hp,hr,ht,hh.speed_tails hp] with f hf hd h hs he
  obtain ⟨a,b,hab,ha,hb⟩ := he
  exact ⟨a,b,hab,ordered_endSlopes hf hd h hs ha hb⟩

/-- Proposition 4.4. The slopes at −∞ and +∞ of an extremal invariant
profile are almost surely deterministic, finite and ordered. -/
theorem proposition_4_4 (hp : IsDirectedLandscapeLaw P) (h : ExtremalPinned P μ) :
    ∃ a b, a ≤ b ∧ ∀ᵐ p ∂μ, EndSlopes p a b :=
  deterministic_ends hp h (h.1.ordered_ends hp)

/-- Theorem 1.3. The extremal invariant probability laws of the recentered
KPZ fixed point are exactly the two-sided Brownian laws with drift and
variance parameter 2. -/
theorem theorem_1_3 (hp : IsDirectedLandscapeLaw P) :
    ExtremalPinned P μ ↔ ∃ d, BrownianLaw μ d :=
  classification_of_fixed_slopes hp (proposition_4_4 hp)

end Shocks
end
