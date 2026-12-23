import Shocks.Radial
import Shocks.Diffusive
import Shocks.Penalized

open Filter Set Topology StationaryHorizon Real
noncomputable section
namespace Shocks

def residual (L : Field) (a t x : ℝ) :=
  (L (t*x) 0 (√t*a) t + (t*x-√t*a)^2/t)/√t

variable {L : Field} {C θ s : ℝ}

theorem residual_small (h : GlobalParabolicBound L C) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ x : ℝ, |residual L a t x| ≤ ε*(1+|x|) := by
  filter_upwards [diffusive_error h a hε,eventually_gt_atTop 0] with t ht hp x
  rw [residual,abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (sqrt_pos.mpr hp)]
  exact (ht x).trans_eq (by ring)

theorem residual_local (h : GlobalParabolicBound L C) (a s θ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => residual L a p.1 (s*p.2))
      ((atTop : Filter ℝ) ×ˢ 𝓝 θ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := 2+|s*θ|
  have hm : 0 < M := by unfold M; positivity
  have hb : ∀ᶠ y in 𝓝 θ, 1+|s*y| < M :=
    (show Continuous (fun y : ℝ => 1+|s*y|) by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (show 1+|s*θ| < M by unfold M; linarith))
  filter_upwards [tendsto_fst.eventually (residual_small h a (div_pos hε hm)),
    tendsto_snd.eventually hb] with p hp hy
  rw [Real.dist_eq,sub_zero]
  exact (hp _).trans_lt ((mul_lt_mul_of_pos_left hy (div_pos hε hm)).trans_eq
    (div_mul_cancel₀ _ hm.ne'))

theorem radial_scale (a b c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radial (r*a) (r*b) (r*c) = r*radial a b c := by
  unfold radial
  rw [show (r*a)^2+(r*b)^2+(r*c)^2 = r^2*(a^2+b^2+c^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem diffusiveData_eq (B : FourPaths) (θ : ℝ) (hs : |s| = 1)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    diffusiveData B θ t (t*(s*y)) =
      √t*(radialError B θ s t y + √t*(2*θ*y)) := by
  have he : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  rw [diffusiveData,mul_div_cancel_left₀ _ ht.ne',radialError,sub_add_cancel,mul_add,
    ← radial_scale _ _ _ (sqrt_nonneg _)]
  congr 1
  unfold radial
  congr 3
  rw [show √t*B 1 (s*y)+2*θ*(t*(s*y)) =
      s*(√t*(√t*(2*θ*y)+s*B 1 (s*y))) by
    linear_combination -2*θ*s*y * (sq_sqrt ht.le) - √t*B 1 (s*y)*he]
  rw [mul_pow,he,one_mul]

def scaledScore (B : FourPaths) (L : Field) (θ s a t y : ℝ) :=
  radialError B θ s t y + residual L a t (s*y) + 2*s*y*a - a^2/√t

theorem scaledScore_eq (B : FourPaths) (L : Field) (θ a : ℝ) (hs : |s| = 1)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (diffusiveData B θ t (t*(s*y)) + L (t*(s*y)) 0 (√t*a) t - θ^2*t)/√t =
      scaledScore B L θ s a t y - √t*(y-θ)^2 := by
  have he : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  rw [diffusiveData_eq B θ hs ht,scaledScore,residual]
  field_simp
  ring_nf
  simp only [he,Real.sq_sqrt ht.le]
  ring


theorem scaledScore_bound {B : FourPaths} (h : GlobalParabolicBound L C)
    (hs : |s| = 1) (hθ : 0 < θ) (hb : ∀ i, Slopes (B i) 0) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop, ∀ y : ℝ, 0 ≤ y →
      scaledScore B L θ s a t y ≤ K*(1+y) := by
  obtain ⟨K,hk,hK⟩ := linear_four hb
  refine ⟨4*K+1+2*|a|,by positivity,?_⟩
  filter_upwards [residual_small h a one_pos] with t ht y hy
  have hh := (le_abs_self _).trans (ht (s*y))
  rw [abs_mul,hs,abs_of_nonneg hy,one_mul,one_mul] at hh
  have hu := le_abs_self (2*s*y*a)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,hs,abs_of_nonneg hy] at hu
  unfold scaledScore
  linarith only [radialError_bound hK hθ hs t hy,hh,hu,abs_nonneg a,
    show 0 ≤ a^2/√t by positivity]

theorem scaledScore_local (B : FourPaths) (h : GlobalParabolicBound L C)
    (hθ : 0 < θ) (s a : ℝ) :
    Tendsto (Function.uncurry (scaledScore B L θ s a)) ((atTop : Filter ℝ) ×ˢ 𝓝 θ)
      (𝓝 (B 0 (s*θ)+s*B 1 (s*θ)+2*s*θ*a)) := by
  have ht : Tendsto (fun p : ℝ × ℝ => √p.1) ((atTop : Filter ℝ) ×ˢ 𝓝 θ) atTop :=
    tendsto_sqrt_atTop.comp tendsto_fst
  have hy : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 θ) (𝓝 θ) := tendsto_snd
  have he := (((radialError_local B hθ s).add (residual_local h a s θ)).add
    ((hy.const_mul (2*s)).mul_const a)).sub ((tendsto_const_nhds (x := a^2)).div_atTop ht)
  rw [add_zero,sub_zero] at he
  exact he

end Shocks
end
