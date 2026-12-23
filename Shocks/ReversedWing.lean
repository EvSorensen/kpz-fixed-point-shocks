import Shocks.SampleComparison

/-! The record-sampled path has a unique maximum. Reversal turns
its backward wing into the right wing of the reversed window. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

theorem reverse_stopAt (T : ℝ≥0) (w : WienerPath) :
    reverseWindow T (stopAt T w) = reverseWindow T w := by
  ext u
  simp [reverseWindow,backward,stopAt]

theorem reversed_peak (T : ℝ≥0) {w : WienerPath}
    (hu : ∀ u, w u = w (firstMax T w) → u = firstMax T w) :
    firstMax T (reverseWindow T w) = T - firstMax T w := by
  let s := firstMax T (reverseWindow T w)
  obtain ⟨hs,he⟩ := firstMax_spec T (reverseWindow T w)
  rw [record_reverseWindow] at he
  change -(w T - w (T-s)) = _ at he
  have hh := hu (T-s) (by rw [(firstMax_spec T w).2]; linarith)
  change s = _
  rw [← hh,tsub_tsub_cancel_of_le hs]

theorem reversed_wing (T : ℝ≥0) {w : WienerPath}
    (hu : ∀ u, w u = w (firstMax T w) → u = firstMax T w) :
    rightWing T (reverseWindow T w) = leftWing T w := by
  rw [rightWing,reversed_peak T hu]
  let s := firstMax T w
  have he : T - (T-s) = s := tsub_tsub_cancel_of_le (firstMax_spec T w).1
  ext u
  change -((-(w T - w (T-(T-s+u)))) - -(w T - w (T-(T-s)))) = w s - w (s-u)
  rw [← tsub_tsub,he]
  ring

theorem reverse_sample (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂markedRecords a T,
      rightWing T (reverseWindow T (stoppedMark a T p)) = leftWing T (markedPath a p) := by
  filter_upwards [marked_peak a T] with p hp
  rw [stoppedMark,Function.comp_apply,reverse_stopAt]
  apply reversed_wing
  intro u h
  rw [hp.1] at h ⊢
  exact (hp.2 u).mp (h.trans ((hp.2 _).mpr rfl))

end Shocks
end
