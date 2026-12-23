import Shocks.HalfLimit
import Shocks.FrontBounds

open Filter Set Topology StationaryHorizon Real

noncomputable section
namespace Shocks

variable {B : FourPaths} {L : Field} {C θ : ℝ}

theorem diffusive_regular (hb : ∀ i, Slopes (B i) 0) (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) :
    Continuous (diffusiveData B θ t) ∧ Admissible (diffusiveData B θ t) := by
  refine ⟨by unfold diffusiveData radial; fun_prop,?_⟩
  obtain ⟨K,hk,hK⟩ := linear_four hb
  let A := 4*√t*K
  let D := A/t + 2*θ
  have hu (x : ℝ) : diffusiveData B θ t x ≤ A + D*|x| := by
    have hh (i) := mul_le_mul_of_nonneg_left (hK i (x/t)) (sqrt_nonneg t)
    simp only [abs_div,abs_of_pos ht] at hh
    have hr := radial_upper (√t*B 1 (x/t)+2*θ*x) (√t*B 2 (x/t)) (√t*B 3 (x/t))
    have ha := abs_add_le (√t*B 1 (x/t)) (2*θ*x)
    simp only [abs_mul,abs_of_nonneg (sqrt_nonneg t),abs_of_pos hθ,abs_of_pos (two_pos : (0:ℝ) < 2)] at hr ha
    have hv := mul_le_mul_of_nonneg_left (le_abs_self (B 0 (x/t))) (sqrt_nonneg t)
    unfold diffusiveData D A
    simp only [div_eq_mul_inv] at hh ha hv hr ⊢
    linarith only [hr,ha,hv,hh 0,hh 1,hh 2,hh 3]
  intro a ha
  refine ⟨A+D^2/(4*a),fun x => ?_⟩
  have hh : D*|x| - a*x^2 ≤ D^2/(4*a) := by
    rw [le_div_iff₀ (by positivity),← sq_abs x]
    nlinarith [sq_nonneg (D-2*a*|x|)]
  linarith [hu x]

def intercept (B : FourPaths) (θ : ℝ) := (B 0 (-θ)-B 1 (-θ)-B 0 θ-B 1 θ)/(4*θ)

theorem competition_limit (h : GlobalParabolicBound L C)
    (hθ : 0 < θ) (hb : ∀ i, Slopes (B i) 0) (a : ℝ) :
    Tendsto (fun t => competition L 0 t 0 (diffusiveData B θ t) (√t*a) / √t)
      atTop (𝓝 (4*θ*(a-intercept B θ))) := by
  have hu := side_limit h (by norm_num : |(1:ℝ)| = 1) hθ hb a
  have hv := side_limit h (by norm_num : |(-1:ℝ)| = 1) hθ hb a
  have he := hu.sub hv
  have hp : halfSide 1 = Ici 0 := by ext; simp [halfSide]
  have hn : halfSide (-1) = Iic 0 := by ext; simp [halfSide]
  simp only [sideHeight,hp,hn,← sub_div,sub_sub_sub_cancel_right,one_mul,neg_mul] at he
  unfold competition intercept
  convert he using 2
  field_simp
  ring

theorem radial_fronts (h : GlobalParabolicBound L C) (ho : Quadrangle L)
    (hc : SliceContinuous L 0) (hθ : 0 < θ) (hb : ∀ i, Slopes (B i) 0) :
    Tendsto (fun t => leftInterface L 0 t 0 (diffusiveData B θ t)/√t) atTop
      (𝓝 (intercept B θ)) ∧
    Tendsto (fun t => rightInterface L 0 t 0 (diffusiveData B θ t)/√t) atTop
      (𝓝 (intercept B θ)) := by
  let b := intercept B θ
  have hs (ε : ℝ) (he : 0 < ε) : ∀ᶠ t in atTop,
      |leftInterface L 0 t 0 (diffusiveData B θ t)/√t - b| < ε ∧
      |rightInterface L 0 t 0 (diffusiveData B θ t)/√t - b| < ε := by
    let x := b-ε/2
    let y := b+ε/2
    have hl := (competition_limit h hθ hb x).eventually (Iio_mem_nhds
      (show 4*θ*(x-b) < 0 from mul_neg_of_pos_of_neg (by positivity) (by unfold x; linarith)))
    have hr := (competition_limit h hθ hb y).eventually (Ioi_mem_nhds
      (show 0 < 4*θ*(y-b) from mul_pos (by positivity) (by unfold y; linarith)))
    filter_upwards [hl,hr,eventually_gt_atTop 0] with t hx hy ht
    have hp := sqrt_pos.mpr ht
    obtain ⟨hf,ha⟩ := diffusive_regular hb hθ ht
    let p := pack (⟨_,hf⟩ : C(ℝ,ℝ)) ha
    have hm : Monotone (competition L 0 t 0 (diffusiveData B θ t)) :=
      competition_mono ho ht (flow_regular h hc ht p).2
    have hh := front_brackets hm (by simpa only [zero_mul] using (div_lt_iff₀ hp).mp hx)
      (by simpa only [zero_mul] using (lt_div_iff₀ hp).mp hy)
    have hw {z : ℝ} (hz : √t*x ≤ z) (hz' : z ≤ √t*y) : |z/√t-b| < ε := by
      have h₁ : x ≤ z/√t := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le hz)
      have h₂ : z/√t ≤ y := (div_le_iff₀ hp).mpr (hz'.trans_eq (mul_comm _ _))
      unfold x at h₁
      unfold y at h₂
      rw [abs_lt]
      constructor <;> linarith
    exact ⟨hw hh.1 hh.2.1,hw hh.2.2.1 hh.2.2.2⟩
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    simpa only [Real.dist_eq] using (hs ε he).mono fun _ hx => hx.1
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    simpa only [Real.dist_eq] using (hs ε he).mono fun _ hx => hx.2

end Shocks
end
