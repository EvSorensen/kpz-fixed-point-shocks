import Shocks.Interfaces

open Filter Set Topology
noncomputable section
namespace Shocks

/-- A variational maximum with a diverging quadratic penalty. The error
may grow linearly on the half-line, and convergence is local at the center. -/
theorem penalized_limit {F : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {a v : ℝ} (ha : 0 ≤ a)
    (hc : Tendsto c atTop atTop)
    (hu : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, ∀ y : ℝ, 0 ≤ y → F t y ≤ K*(1+y))
    (hl : Tendsto (Function.uncurry F) ((atTop : Filter ℝ) ×ˢ 𝓝 a) (𝓝 v)) :
    Tendsto (fun t => sSup ((fun y => F t y - c t*(y-a)^2) '' Ici 0)) atTop (𝓝 v) := by
  obtain ⟨K,hk,hK⟩ := hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  obtain ⟨s,hs,u,hu',h⟩ := Filter.mem_prod_iff.mp
    (Metric.tendsto_nhds.mp hl _ he)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu'
  let B := (K*(2+a)+|v|)/δ^2
  have hb : 0 ≤ B := by unfold B; positivity
  filter_upwards [hs,hK,hc.eventually (eventually_ge_atTop (K+B))] with t ht hkt hct
  let G := fun y => F t y - c t*(y-a)^2
  have hw (y : ℝ) (hy : |y-a| < δ) : |F t y - v| < ε/2 := by
    have hmem : (t,y) ∈ s ×ˢ u := ⟨ht,hd (by simpa [Real.dist_eq] using hy)⟩
    rw [← Real.dist_eq]
    exact h hmem
  have htop : v+ε/2 ∈ upperBounds (G '' Ici 0) := by
    rintro _ ⟨y,hy,rfl⟩
    change 0 ≤ y at hy
    dsimp only [G]
    rcases lt_or_ge |y-a| δ with hnear|hfar
    · have hp : 0 ≤ c t := by linarith
      linarith only [(abs_lt.mp (hw y hnear)).2,mul_nonneg hp (sq_nonneg (y-a))]
    · have hd' : δ^2 ≤ (y-a)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hfar 2
      have heq : B * δ^2 = K*(2+a)+|v| := div_mul_cancel₀ _ (by positivity)
      have hs' : 1+y ≤ 2+a+(y-a)^2 := by nlinarith [sq_nonneg (y-a-1/2)]
      linarith only [hkt y hy, mul_le_mul_of_nonneg_left hs' hk.le,
        mul_le_mul_of_nonneg_right hct (sq_nonneg (y-a)),heq,
        mul_le_mul_of_nonneg_left hd' hb,neg_le_abs v,hε]
  have hm : G a ∈ G '' Ici 0 := mem_image_of_mem G ha
  have hh := le_csSup (show BddAbove (G '' Ici 0) from ⟨_,htop⟩) hm
  have hhi := csSup_le (show (G '' Ici 0).Nonempty from ⟨_,hm⟩) htop
  have hlow := (abs_lt.mp (hw a (by simpa using hδ))).1
  rw [show G a = F t a by simp [G]] at hh
  change dist (sSup (G '' Ici 0)) v < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end Shocks
end
