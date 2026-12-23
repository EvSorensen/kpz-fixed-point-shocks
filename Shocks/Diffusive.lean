import Shocks.Interfaces
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import StationaryHorizon.LandscapeNoise

/-! Uniform control of the landscape after diffusive height scaling. -/

open Filter Set Topology StationaryHorizon Real
noncomputable section
namespace Shocks

theorem small_logs {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ N : ℝ, 2 ≤ N → t ≤ 2*N →
      log (2*N/t)^((4:ℝ)/3) * log N^((2:ℝ)/3) ≤ δ*(2*N)^((1:ℝ)/6) := by
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/6)).bound hδ
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with t ht ht' N hn hN
  have hp : 0 < t := by linarith
  have hn' : 0 < N := by linarith
  have hh := hT (2*N) (ht.trans hN)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (log_nonneg (by linarith :
    1 ≤ 2*N)) (2:ℝ)),abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2*N)
      ((1:ℝ)/6))] at hh
  have h₁ := log_nonneg ((one_le_div hp).mpr hN)
  have h₂ := log_nonneg (show 1 ≤ N by linarith)
  have ha := log_le_log (by positivity : 0 < 2*N/t) (div_le_self (by positivity) ht')
  have hb := log_le_log hn' (show N ≤ 2*N by linarith)
  apply le_trans _ hh
  calc
    _ ≤ log (2*N)^((4:ℝ)/3) * log (2*N)^((2:ℝ)/3) :=
      mul_le_mul (rpow_le_rpow h₁ ha (by norm_num)) (rpow_le_rpow h₂ hb (by norm_num))
        (rpow_nonneg h₂ _) (rpow_nonneg (h₁.trans ha) _)
    _ = _ := by
      rw [← rpow_add_of_nonneg (h₂.trans hb) (by norm_num) (by norm_num),
        show (4:ℝ)/3 + 2/3 = 2 by norm_num]

theorem diffusive_error {L : Field} {C : ℝ} (h : GlobalParabolicBound L C)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ y : ℝ,
      |L (t*y) 0 (√t*a) t + (t*y-√t*a)^2/t| ≤ √t*ε*(1+|y|) := by
  let K := 2*(4+|a|)
  have hk : 2 ≤ K := by unfold K; linarith [abs_nonneg a]
  have hk' : 0 < K := by linarith
  have hc := h.1
  filter_upwards [small_logs (show 0 < ε/(C*K) by positivity),eventually_ge_atTop 1]
    with t ht ht' y
  have hp : 0 < t := by linarith
  let R := exitRadius (√t*a) 0 t (t*y)
  let N := 2+R
  have hr : 0 ≤ R := sqrt_nonneg _
  have hn : 2 ≤ N := by unfold N; linarith
  have hN : t ≤ 2*N := by
    have he : R^2 = (√t*a)^2 + (t*y)^2 + (0:ℝ)^2 + t^2 := sq_sqrt (by positivity)
    unfold N
    nlinarith [sq_nonneg (√t*a),sq_nonneg (t*y)]
  have hny : 2*N ≤ t*(K*(1+|y|)) := by
    have hu : R ≤ |√t*a|+|t*y|+|0|+|t| := exitRadius_le _ _ _ _
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos hp,abs_zero] at hu
    have hs : √t ≤ t := sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
    unfold N K
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg a),mul_nonneg hp.le (abs_nonneg y),
      mul_nonneg (mul_nonneg hp.le (abs_nonneg a)) (abs_nonneg y)]
  have hb := h.2 (t*y) 0 (√t*a) t hp
  simp only [sub_zero] at hb
  have hrp : (2*N)^((1:ℝ)/6) ≤ t^((1:ℝ)/6)*(K*(1+|y|)) := by
    refine (rpow_le_rpow (by linarith) hny (by norm_num : (0:ℝ) ≤ 1/6)).trans ?_
    rw [Real.mul_rpow hp.le (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_self_of_one_le (by nlinarith [abs_nonneg y]) (by norm_num)
  refine hb.trans ?_
  rw [mul_assoc (C*_)]
  apply (mul_le_mul_of_nonneg_left ((ht N hn hN).trans
    (mul_le_mul_of_nonneg_left hrp (by positivity))) (by positivity : 0 ≤ C*t^((1:ℝ)/3))).trans_eq
  rw [sqrt_eq_rpow,show (1:ℝ)/2 = 1/3 + 1/6 by norm_num,Real.rpow_add hp]
  field_simp

end Shocks
end
