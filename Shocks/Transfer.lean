import Shocks.Interfaces

open Set Filter Topology

noncomputable section
namespace Shocks

/-- Deterministic estimate for Lemma 5.1. Every zero, including either endpoint
of a flat interval, can be treated with the same bound. -/
theorem zero_error {J : ℝ → ℝ} {d ε M b : ℝ} (hd : 0 < d) (he : 0 ≤ ε)
    (hM : ∀ x, |J x - J 0 - d*x| - ε*|x| ≤ M) (hb : J b = 0) :
    (d-ε)*|J 0 + d*b| ≤ d*M + ε*|J 0| := by
  have h := hM b
  rw [hb,show (0 : ℝ) - J 0 - d*b = -(J 0 + d*b) by ring,abs_neg] at h
  have ht : d*|b| ≤ |J 0 + d*b| + |J 0| := by
    have ht := abs_sub (J 0 + d*b) (J 0)
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hd] at ht
    exact ht
  linarith only [mul_le_mul_of_nonneg_left h hd.le,mul_le_mul_of_nonneg_left ht he]

theorem width_error {J : ℝ → ℝ} {d ε M a b : ℝ} (hd : 0 < d)
    (he : 0 ≤ ε) (hed : ε < d)
    (hM : ∀ x, |J x - J 0 - d*x| - ε*|x| ≤ M) (ha : J a = 0) (hb : J b = 0) :
    (d-ε)*d*|b-a| ≤ 2*(d*M + ε*|J 0|) := by
  have ht : d*|b-a| ≤ |J 0 + d*b| + |J 0 + d*a| := by
    have h := abs_sub (J 0 + d*b) (J 0 + d*a)
    rw [show J 0 + d*b - (J 0 + d*a) = d*(b-a) by ring,abs_mul,abs_of_pos hd] at h
    exact h
  linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hed.le),
    zero_error hd he hM ha,zero_error hd he hM hb]

end Shocks
