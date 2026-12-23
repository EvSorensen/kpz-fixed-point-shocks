import Shocks.Envelope
import Shocks.Borel

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

/-- Uniform control of the centered path near zero and on both tails. -/
def cone (r b : ℝ) := {p : CFP | ∀ x, |path p x - path p 0| ≤ r+b*|x|}

theorem closed_cone (r b : ℝ) : IsClosed (cone r b) := by
  simp only [cone,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le
    ((((continuous_eval_const x).comp continuous_path).sub
      ((continuous_eval_const 0).comp continuous_path)).abs) continuous_const

theorem exists_cone {p : CFP} (hs : Slopes (path p) 0) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℕ, p ∈ cone r b := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp ((path p).continuous.continuousAt
    (x := 0)) r hr
  let M := envelope 0 1 (path p)
  obtain ⟨b,hb⟩ := exists_nat_gt (1 + |M|/δ)
  refine ⟨b,fun x => ?_⟩
  rcases lt_or_ge |x| δ with hx|hx
  · have hh := h (x := x) (by simpa [Real.dist_eq] using hx)
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right (by positivity))
  have hu := le_envelope (path p).continuous hs one_pos x
  rw [zero_mul,sub_zero,one_mul] at hu
  have hw : |M| < ((b:ℝ)-1)*δ := (div_lt_iff₀ hδ).mp (by linarith)
  have hb' : 0 ≤ (b:ℝ)-1 := by linarith [show 0 ≤ |M|/δ by positivity]
  have hh := hw.trans_le (mul_le_mul_of_nonneg_left hx hb')
  change |path p x - path p 0| - |x| ≤ M at hu
  linarith [le_abs_self M]

theorem cone_tail {μ : Measure CFP} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ p ∂μ, Slopes (path p) 0) {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ b : ℕ, μ (cone r b)ᶜ < δ := by
  let A (n : ℕ) := (cone r n)ᶜ
  have hm (n : ℕ) : NullMeasurableSet (A n) μ :=
    (closed_cone _ _).measurableSet.compl.nullMeasurableSet
  have ha : Antitone A := by
    intro m n h p hn hp
    exact hn fun x => (hp x).trans (by gcongr)
  have he : μ (⋂ n, A n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with p hp
    obtain ⟨b,hb⟩ := exists_cone hp hr
    exact fun h => mem_iInter.mp h b hb
  have ht := tendsto_measure_iInter_atTop hm ha ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  exact (ht.eventually (Iio_mem_nhds hδ)).exists


theorem rescale_cone {p : CFP} {r b q ε a t : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hb : b ≤ ε/2*q) (hp : p ∈ cone r b)
    (he : ∀ x, path p x = (f (q^2*x) - 2*a*(q^2*x) - a^2*t) / q) (x : ℝ) :
    |f x - f 0 - 2*a*x| ≤ q*r + ε/2*|x| := by
  have hh := hp (x/q^2)
  rw [he,he,mul_zero,mul_zero,sub_zero,mul_div_cancel₀ x (by positivity : q^2 ≠ 0),
    ← sub_div,sub_sub_sub_cancel_right,sub_right_comm,abs_div,abs_of_pos hq,
    div_le_iff₀ hq] at hh
  apply hh.trans
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))) hq.le).trans_eq ?_
  rw [abs_div,abs_of_pos (sq_pos_of_pos hq)]
  field_simp

theorem gap_cone {f g : ℝ → ℝ} {r θ q ε : ℝ} (hq : 0 < q)
    (hf : ∀ x, |f x - f 0 - 2*(-θ)*x| ≤ q*r + ε/2*|x|)
    (hg : ∀ x, |g x - g 0 - 2*θ*x| ≤ q*r + ε/2*|x|) :
    |q⁻¹ * envelope (4*θ) ε (fun x => g x - f x)| ≤ 2*r := by
  let J := fun x => g x - f x
  have hu (x : ℝ) : |J x - J 0 - 4*θ*x| - ε*|x| ≤ q*(2*r) := by
    rw [show J x - J 0 - 4*θ*x =
      (g x - g 0 - 2*θ*x) - (f x - f 0 - 2*(-θ)*x) by unfold J; ring]
    linarith only [hf x,hg x,abs_sub (g x - g 0 - 2*θ*x) (f x - f 0 - 2*(-θ)*x)]
  have hlo : 0 ≤ envelope (4*θ) ε J := by
    have h := le_ciSup (f := fun x => |J x - J 0 - 4*θ*x| - ε*|x|)
      (show BddAbove (range _) from ⟨q*(2*r),by rintro _ ⟨x,rfl⟩; exact hu x⟩) 0
    simpa [envelope] using h
  rw [abs_of_nonneg (mul_nonneg (by positivity) hlo),inv_mul_le_iff₀ hq]
  exact ciSup_le hu

end Shocks
end
