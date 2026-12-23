import Shocks.Envelope

open Filter Set Topology Real

noncomputable section
namespace Shocks

def radial (x y z : ℝ) := √(x^2+y^2+z^2)

theorem radial_upper (x y z : ℝ) : radial x y z ≤ |x|+|y|+|z| := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_abs x,sq_abs y,sq_abs z,mul_nonneg (abs_nonneg x) (abs_nonneg y),
    mul_nonneg (abs_nonneg z) (by positivity : 0 ≤ |x|+|y|)]

theorem radial_residual {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    0 ≤ radial x y z - x ∧ radial x y z - x ≤ (y^2+z^2)/x := by
  have hl : x ≤ radial x y z := le_sqrt_of_sq_le (by nlinarith [sq_nonneg y,sq_nonneg z])
  have he : (radial x y z)^2 = x^2+y^2+z^2 := sq_sqrt (by positivity)
  refine ⟨sub_nonneg.mpr hl,(le_div_iff₀ hx).mpr ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (hx.le.trans hl)]

theorem radial_tendsto {ι : Type*} {l : Filter ι} {x y z : ι → ℝ} {a b : ℝ}
    (hx : Tendsto x l atTop) (hy : Tendsto y l (𝓝 a)) (hz : Tendsto z l (𝓝 b)) :
    Tendsto (fun i => radial (x i) (y i) (z i) - x i) l (𝓝 0) := by
  have h := (hx.eventually (eventually_gt_atTop (0:ℝ))).mono fun i hi =>
    radial_residual hi (y i) (z i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (((hy.pow 2).add (hz.pow 2)).div_atTop hx) (h.mono fun _ hp => hp.1) (h.mono fun _ hp => hp.2)

abbrev FourPaths := Fin 4 → C(ℝ,ℝ)

def radialData (B : FourPaths) (θ x : ℝ) :=
  B 0 x + radial (B 1 x + 2*θ*x) (B 2 x) (B 3 x)

def diffusiveData (B : FourPaths) (θ t x : ℝ) :=
  √t * B 0 (x/t) + radial (√t * B 1 (x/t) + 2*θ*x) (√t * B 2 (x/t)) (√t * B 3 (x/t))

def radialError (B : FourPaths) (θ s t y : ℝ) :=
  B 0 (s*y) + radial (√t*(2*θ*y) + s*B 1 (s*y)) (B 2 (s*y)) (B 3 (s*y)) - √t*(2*θ*y)

theorem radialError_local (B : FourPaths) {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    Tendsto (Function.uncurry (radialError B θ s)) ((atTop : Filter ℝ) ×ˢ 𝓝 θ)
      (𝓝 (B 0 (s*θ)+s*B 1 (s*θ))) := by
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 θ
  have ht : Tendsto (fun p : ℝ × ℝ => √p.1) l atTop := tendsto_sqrt_atTop.comp tendsto_fst
  have hy : Tendsto Prod.snd l (𝓝 θ) := tendsto_snd
  have h (i : Fin 4) := ((B i).continuous.tendsto (s*θ)).comp (hy.const_mul s)
  have h₁ := (h 1).const_mul s
  have hu := (ht.atTop_mul_pos (by positivity : 0 < 2*θ*θ) (hy.const_mul (2*θ))).atTop_add h₁
  have he := ((h 0).add h₁).add (radial_tendsto hu (h 2) (h 3))
  rw [add_zero] at he
  apply he.congr
  intro p
  simp only [Function.uncurry,Function.comp_apply,radialError]
  ring

theorem linear_four {B : FourPaths} (hs : ∀ i, Slopes (B i) 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ i x, |B i x| ≤ K*(1+|x|) := by
  let M (i : Fin 4) := |envelope 0 1 (B i)| + |B i 0|
  obtain ⟨A,hA⟩ := (finite_range M).bddAbove
  refine ⟨|A|+1,by positivity,fun i x => ?_⟩
  have hh := le_envelope (B i).continuous (hs i) one_pos x
  rw [zero_mul,sub_zero,one_mul] at hh
  have ha : M i ≤ A := hA (mem_range_self i)
  unfold M at ha
  have hb := le_abs_self (|B i x|-|B i 0|)
  linarith [le_abs_self A,le_abs_self (envelope 0 1 (B i)),
    mul_nonneg (abs_nonneg A) (abs_nonneg x),abs_abs_sub_abs_le (B i x) (B i 0)]

theorem radialError_bound {B : FourPaths} {K θ s y : ℝ} (hk : ∀ i x, |B i x| ≤ K*(1+|x|))
    (hθ : 0 < θ) (hs : |s| = 1) (t : ℝ) (hy : 0 ≤ y) :
    radialError B θ s t y ≤ 4*K*(1+y) := by
  have h (i) := hk i (s*y)
  simp only [abs_mul,hs,abs_of_nonneg hy,one_mul] at h
  have hb := radial_upper (√t*(2*θ*y) + s*B 1 (s*y)) (B 2 (s*y)) (B 3 (s*y))
  have hu := abs_add_le (√t*(2*θ*y)) (s*B 1 (s*y))
  rw [abs_of_nonneg (by positivity : 0 ≤ √t*(2*θ*y)),abs_mul s,hs,one_mul] at hu
  unfold radialError
  linarith only [hb,hu,h 0,h 1,h 2,h 3,le_abs_self (B 0 (s*y))]

end Shocks
end
