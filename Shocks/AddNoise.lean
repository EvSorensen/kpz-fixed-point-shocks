import Shocks.WingLimit
import Shocks.NoiseCut

/-! Adding an independent Brownian motion to the recentered noise.
Conditioning on the first component fixes the cut time. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def observedWings (T : ℝ≥0) (p : WienerPath × WienerPath) :=
  noiseCut T (firstMax T p.1) p.2 + wingPair T p.1

def clippedWings (T : ℝ≥0) (p : WienerPath × WienerPair) :=
  clipNoise T (firstMax T p.1) p.2 + wingPair T p.1

def freeWings (T : ℝ≥0) (p : WienerPath × WienerPair) := p.2 + wingPair T p.1

theorem measurable_observedWings (T : ℝ≥0) : Measurable (observedWings T) :=
  ((continuous_noiseCut T).measurable.comp
    (((measurable_firstMax T).comp measurable_fst).prodMk measurable_snd)).add
      ((measurable_wingPair T).comp measurable_fst)

theorem measurable_clippedWings (T : ℝ≥0) : Measurable (clippedWings T) :=
  ((continuous_clipNoise T).measurable.comp
    (((measurable_firstMax T).comp measurable_fst).prodMk measurable_snd)).add
      ((measurable_wingPair T).comp measurable_fst)

theorem measurable_freeWings (T : ℝ≥0) : Measurable (freeWings T) :=
  measurable_snd.add ((measurable_wingPair T).comp measurable_fst)

theorem observedWings_law (T : ℝ≥0) (P : Measure WienerPath) :
    (P.prod wiener).map (observedWings T) = (P.prod doubleWiener).map (clippedWings T) := by
  ext A hA
  rw [Measure.map_apply (measurable_observedWings T) hA,
    Measure.map_apply (measurable_clippedWings T) hA,
    Measure.prod_apply (measurable_observedWings T hA),
    Measure.prod_apply (measurable_clippedWings T hA)]
  apply lintegral_congr
  intro w
  let s := firstMax T w
  let D := (fun b => b + wingPair T w) ⁻¹' A
  have hd : MeasurableSet D := (measurable_id.add measurable_const) hA
  have h₁ : Measurable (noiseCut T s) :=
    (continuous_noiseCut T).measurable.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (clipNoise T s) :=
    (continuous_clipNoise T).measurable.comp (measurable_const.prodMk measurable_id)
  change wiener (noiseCut T s ⁻¹' D) = doubleWiener (clipNoise T s ⁻¹' D)
  rw [← Measure.map_apply h₁ hd,noiseCut_law,Measure.map_apply h₂ hd]

theorem stopped_clipped_eq (n : ℕ) (T : ℝ≥0) (p : WienerPath × WienerPair)
    (hp : p.1 ∉ edgeEvent n T) :
    stopBoth n (clippedWings T p) = stopBoth n (freeWings T p) := by
  have h₁ : (n:ℝ≥0) ≤ firstMax T p.1 := le_of_not_gt fun h => hp (.inl h)
  have h₂ : (n:ℝ≥0) ≤ T-firstMax T p.1 := le_of_not_gt fun h => hp (.inr h)
  apply Prod.ext
  · ext u
    change p.2.1 (min (min u n) (firstMax T p.1)) + _ = p.2.1 (min u n) + _
    rw [min_eq_left ((min_le_right _ _).trans h₁)]
  ext u
  change p.2.2 (min (min u n) (T-firstMax T p.1)) + _ = p.2.2 (min u n) + _
  rw [min_eq_left ((min_le_right _ _).trans h₂)]

end Shocks
end
