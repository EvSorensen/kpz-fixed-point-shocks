import Shocks.RadialScore

open Filter Set Topology StationaryHorizon Real
noncomputable section
namespace Shocks

def halfSide (s : ℝ) := {x : ℝ | 0 ≤ s*x}

theorem halfSide_image {t s : ℝ} (ht : 0 < t) (hs : |s| = 1) :
    (fun y => t*(s*y)) '' Ici 0 = halfSide s := by
  have he : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change 0 ≤ y at hy
    change 0 ≤ s*(t*(s*y))
    rw [show s*(t*(s*y)) = t*y*s^2 by ring,he, mul_one]
    positivity
  · intro hx
    refine ⟨s*x/t,div_nonneg hx ht.le,?_⟩
    dsimp only
    rw [← mul_div_assoc,mul_div_cancel₀ _ ht.ne',← mul_assoc,← sq,he,one_mul]

theorem sup_change {S : Set ℝ} (hne : S.Nonempty) {c r : ℝ} (hr : 0 < r)
    (hb : BddAbove ((fun x => (x-c)/r) '' S)) :
    (sSup S - c)/r = sSup ((fun x => (x-c)/r) '' S) := by
  let e : ℝ ≃o ℝ := {
    toFun := fun x => (x-c)/r
    invFun := fun x => x*r+c
    left_inv := fun x => by dsimp only; rw [div_mul_cancel₀ _ hr.ne',sub_add_cancel]
    right_inv := fun x => by dsimp only; rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hr.ne']
    map_rel_iff' := by
      intro x y
      exact (div_le_div_iff_of_pos_right hr).trans (sub_le_sub_iff_right c) }
  have h : BddAbove S := by
    obtain ⟨A,hA⟩ := hb
    refine ⟨A*r+c,fun x hx => ?_⟩
    have he : (x-c)/r ≤ A := hA (mem_image_of_mem _ hx)
    linarith [(div_le_iff₀ hr).mp he]
  exact e.map_csSup' hne h

def sideHeight (L : Field) (f : ℝ → ℝ) (s t x : ℝ) :=
  sSup ((fun y => f y + L y 0 x t) '' halfSide s)

theorem side_limit {B : FourPaths} {L : Field} {C s θ : ℝ}
    (h : GlobalParabolicBound L C) (hs : |s| = 1) (hθ : 0 < θ)
    (hb : ∀ i, Slopes (B i) 0) (a : ℝ) :
    Tendsto (fun t => (sideHeight L (diffusiveData B θ t) s t (√t*a) - θ^2*t)/√t)
      atTop (𝓝 (B 0 (s*θ)+s*B 1 (s*θ)+2*s*θ*a)) := by
  have hu := scaledScore_bound h hs hθ hb a
  have hl := penalized_limit hθ.le tendsto_sqrt_atTop hu (scaledScore_local B h hθ s a)
  apply hl.congr'
  obtain ⟨K,hk,hK⟩ := hu
  filter_upwards [eventually_gt_atTop 0,hK,tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop K)] with t ht hkt hk'
  let G := fun y => scaledScore B L θ s a t y - √t*(y-θ)^2
  let S := (fun x => diffusiveData B θ t x + L x 0 (√t*a) t) '' halfSide s
  have he : (fun z => (z-θ^2*t)/√t) '' S = G '' Ici 0 := by
    unfold S
    rw [← halfSide_image ht hs,image_image,image_image]
    exact congrArg (fun f => f '' Ici 0) (funext (scaledScore_eq B L θ a hs ht))
  have hn : S.Nonempty := ⟨_,mem_image_of_mem _ (show (0:ℝ) ∈ halfSide s by simp [halfSide])⟩
  have hbd : BddAbove (G '' Ici 0) := by
    refine ⟨K*(2+θ),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have hs' : 1+y ≤ 2+θ+(y-θ)^2 := by nlinarith [sq_nonneg (y-θ-1/2)]
    unfold G
    linarith only [hkt y hy,mul_le_mul_of_nonneg_left hs' hk.le,
      mul_le_mul_of_nonneg_right hk' (sq_nonneg (y-θ))]
  change sSup (G '' Ici 0) = (sSup S - θ^2*t)/√t
  rw [sup_change hn (sqrt_pos.mpr ht) (by rwa [he]),he]

end Shocks
end
