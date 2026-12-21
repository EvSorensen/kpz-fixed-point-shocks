import Shocks.Evolution
import StationaryHorizon.TailLimits

open Set Filter Topology StationaryHorizon

noncomputable section
namespace Shocks

/-- Equal finite slopes on the two tails. -/
def Slopes (f : ℝ → ℝ) (d : ℝ) :=
  ∀ l ∈ ({atTop,atBot} : Set (Filter ℝ)), Tendsto (fun x => f x / x) l (𝓝 d)

def Y (θ : ℝ) : Set (CFP × CFP) :=
  {p | Slopes (path p.1) (-(2*θ)) ∧ Slopes (path p.2) (2*θ)}

def X (θ : ℝ) : Set (CFP × CFP) :=
  {p | p ∈ Y θ ∧ Monotone (fun x => path p.2 x - path p.1 x)}

def V (θ : ℝ) : Set CFP :=
  {p | ∀ l ∈ ({atTop,atBot} : Set (Filter ℝ)),
    Tendsto (fun x => path p x / |x|) l (𝓝 (2*θ))}

def pinned : Set CFP := {p | path p 0 = 0}
def X₀ (θ : ℝ) := X θ ∩ pinned ×ˢ pinned
def Y₀ (θ : ℝ) := Y θ ∩ pinned ×ˢ pinned
def V₀ (θ : ℝ) := V θ ∩ pinned

variable {f g : ℝ → ℝ} {a b θ : ℝ}

/-- A finite asymptotic slope on both tails supplies the linear bound
required by the stationary-horizon comparison theory. -/
theorem Slopes.toUC (h : Slopes f a) (hf : Continuous f) :
    IsUC (fun x => (f x : EReal)) := by
  refine ⟨(EReal.continuous_coe_iff.mpr hf).upperSemicontinuous,?_,⟨0,EReal.bot_lt_coe _⟩⟩
  let B := |a|+1
  have hb : 0 < B := by unfold B; positivity
  have he (l : Filter ℝ) (hl : l ∈ ({atTop,atBot} : Set (Filter ℝ))) :
      ∀ᶠ x in l, |f x / x| < B :=
    (h l hl).abs.eventually (Iio_mem_nhds (show |a| < B by unfold B; linarith))
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((he atTop (by simp)).and (eventually_gt_atTop 0))
  obtain ⟨s,hs⟩ := eventually_atBot.mp ((he atBot (by simp)).and (eventually_lt_atBot 0))
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := s) (b := r) |>.image hf).bddAbove
  refine ⟨|A|+1,B,by positivity,hb,fun x => EReal.coe_le_coe_iff.mpr ?_⟩
  have ht (hx : |f x / x| < B) (hne : x ≠ 0) : f x ≤ |A|+1+B*|x| := by
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr hne)] at hx
    linarith [le_abs_self (f x),abs_nonneg A]
  rcases le_total r x with hx|hx
  · exact ht (hr x hx).1 (hr x hx).2.ne'
  rcases le_total x s with hy|hy
  · exact ht (hs x hy).1 (hs x hy).2.ne
  have hfx : f x ≤ A := hA (mem_image_of_mem f ⟨hy,hx⟩)
  linarith [le_abs_self A,mul_nonneg hb.le (abs_nonneg x)]

theorem Slopes.crossing (hf : Slopes f a) (hg : Slopes g b) (hab : a < b)
    (cf : Continuous f) (cg : Continuous g)
    (hm : Monotone (fun x => g x - f x)) : Crossing f g := by
  have he (l : Filter ℝ) (hl : l ∈ ({atTop,atBot} : Set (Filter ℝ))) :
      ∀ᶠ x in l, f x / x < g x / x := (hf l hl).eventually_lt (hg l hl) hab
  apply crossing_of_tails cf cg hm
  · obtain ⟨x,hx,hneg⟩ := ((he atBot (by simp)).and (eventually_lt_atBot 0)).exists
    have hh := (div_lt_iff_of_neg hneg).mp hx
    rw [div_mul_cancel₀ _ hneg.ne] at hh
    exact ⟨x,hh⟩
  · obtain ⟨x,hx,hpos⟩ := ((he atTop (by simp)).and (eventually_gt_atTop 0)).exists
    exact ⟨x,(div_lt_div_iff_of_pos_right hpos).mp hx⟩

variable {L : Field} {C s t : ℝ}

theorem Slopes.flow (hf : Slopes f a) (cf : Continuous f)
    (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s) (hst : s < t) :
    Slopes (Shocks.flow L s t f) a := by
  intro l hm
  have ht := (hL.slope_limits (hf.toUC cf) hl hst l hm).2.2 (a : EReal)
  change Tendsto (slopeAt (fun x => (f x : EReal))) l (𝓝 (a : EReal)) →
    Tendsto (slopeAt (fun x => (Shocks.flow L s t f x : EReal))) l (𝓝 (a : EReal)) at ht
  rw [show slopeAt (fun x => (f x : EReal)) = _ from funext (slopeAt_real f),
    show slopeAt (fun x => (Shocks.flow L s t f x : EReal)) = _ from
      funext (slopeAt_real (Shocks.flow L s t f))] at ht
  exact EReal.tendsto_coe.mp (ht (EReal.tendsto_coe.mpr (hf l hm)))

/-- The ordered pair stays ordered and retains both asymptotic slopes. -/
theorem preserve_X (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hq : Quadrangle L) (hst : s < t) {p q : CFP} (hx : (p,q) ∈ X θ) :
    (evolveProfile hL hl hst p, evolveProfile hL hl hst q) ∈ X θ := by
  obtain ⟨⟨hf,hg⟩,hm⟩ := hx
  have cf := (path p).continuous
  have cg := (path q).continuous
  refine ⟨⟨hf.flow cf hL hl hst,hg.flow cg hL hl hst⟩,?_⟩
  have ho := (real_increment_order (path p) (path q)).mpr (by
    intro x y hxy
    have h := hm hxy
    change path q x - path p x ≤ path q y - path p y at h
    linarith)
  intro x y hxy
  have h := hq.preserve_order hst (hf.toUC cf) (hg.toUC cg)
    (flow_regular hL hl hst p).2 (flow_regular hL hl hst q).2 ho hxy
  change flow L s t (path p) y - flow L s t (path p) x ≤
    flow L s t (path q) y - flow L s t (path q) x at h
  change flow L s t (path q) x - flow L s t (path p) x ≤
    flow L s t (path q) y - flow L s t (path p) y
  linarith

theorem crossing_X (hθ : 0 < θ) {p q : CFP} (hx : (p,q) ∈ X θ) :
    Crossing (path p) (path q) :=
  hx.1.1.crossing hx.1.2 (by linarith) (path p).continuous (path q).continuous hx.2

/-- Proposition 2.3 for a fixed realization. -/
theorem proposition_2_3 (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hq : Quadrangle L) (hst : s < t) (hθ : 0 < θ) {p q : CFP} (hx : (p,q) ∈ X θ) :
    leftShock (flow L s t (path p)) (flow L s t (path q)) =
      leftInterface L s t (leftShock (path p) (path q)) (fun x => max (path p x) (path q x)) ∧
    rightShock (flow L s t (path p)) (flow L s t (path q)) =
      rightInterface L s t (rightShock (path p) (path q)) (fun x => max (path p x) (path q x)) :=
  interfaces (crossing_X hθ hx) (flow_regular hL hl hst p).2 (flow_regular hL hl hst q).2
    (crossing_X hθ (preserve_X hL hl hq hst hx))

end Shocks
