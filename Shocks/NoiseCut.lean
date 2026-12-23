import Shocks.ReverseWindow
import StationaryHorizon.FourPaths

/-! Splitting an independent Brownian motion about a deterministic
time and clipping its two increments at the window boundaries. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology Function
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

theorem continuous_stopAt_pair : Continuous (uncurry stopAt) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ≥0 × WienerPath) × ℝ≥0 => p.1.2 (min p.2 p.1.1))
  fun_prop

def noiseCut (T s : ℝ≥0) (b : WienerPath) : WienerPair :=
  (reverseWindow s b,stopAt (T-s) (brownianIncrementPath s b))

def clipNoise (T s : ℝ≥0) : WienerPair → WienerPair :=
  Prod.map (stopAt s) (stopAt (T-s))

theorem continuous_noiseCut (T : ℝ≥0) : Continuous (uncurry (noiseCut T)) := by
  have h : Continuous (fun p : ℝ≥0 × WienerPath => T-p.1) := by fun_prop
  exact continuous_backward.neg.prodMk (continuous_stopAt_pair.comp (h.prodMk continuous_forward))

theorem continuous_clipNoise (T : ℝ≥0) : Continuous (uncurry (clipNoise T)) := by
  have h : Continuous (fun p : ℝ≥0 × WienerPair => T-p.1) := by fun_prop
  exact (continuous_stopAt_pair.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_stopAt_pair.comp (h.prodMk continuous_snd.snd))

theorem reverseWindow_independent (s : ℝ≥0) :
    IndepFun (reverseWindow s) (brownianIncrementPath s) wiener := by
  have h := (stop_shift_independent s).comp (measurable_reverseWindow s) measurable_id
  have he : reverseWindow s ∘ stopAt s = reverseWindow s := by
    funext w
    ext u
    simp [reverseWindow,backward,stopAt]
  rw [he] at h
  exact h

theorem noiseCut_law (T s : ℝ≥0) :
    wiener.map (noiseCut T s) = doubleWiener.map (clipNoise T s) := by
  have hm := (stopAt_measurable (T-s)).comp (shift_wiener s).measurable
  have h := (reverseWindow_independent s).comp measurable_id (stopAt_measurable (T-s))
  have he := h.map_prod_eq_prod_map_map (measurable_reverseWindow s).aemeasurable hm.aemeasurable
  change wiener.map (noiseCut T s) = (wiener.map (reverseWindow s)).prod
    (wiener.map (stopAt (T-s) ∘ brownianIncrementPath s)) at he
  rw [he,reverseWindow_law,← Measure.map_map (stopAt_measurable _) (shift_wiener s).measurable,
    (shift_wiener s).map_eq,Measure.map_prod_map _ _ (stopAt_measurable _) (stopAt_measurable _)]
  rfl

end Shocks
end
