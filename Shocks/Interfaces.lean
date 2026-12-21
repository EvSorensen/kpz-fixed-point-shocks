import StationaryHorizon.ExitOrder

open Set Filter Topology
open StationaryHorizon

noncomputable section
namespace Shocks

def zeros (f g : ℝ → ℝ) := {x | f x = g x}
def leftShock (f g : ℝ → ℝ) := sInf (zeros f g)
def rightShock (f g : ℝ → ℝ) := sSup (zeros f g)

def recenter (p : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (p+x) - f p

/-- The paths may coincide throughout a nontrivial interval. -/
structure Crossing (f g : ℝ → ℝ) : Prop where
  mono : Monotone (fun x => g x - f x)
  left : IsLeast (zeros f g) (leftShock f g)
  right : IsGreatest (zeros f g) (rightShock f g)

variable {f g : ℝ → ℝ}

theorem crossing_of_tails (hf : Continuous f) (hg : Continuous g)
    (hm : Monotone (fun x => g x - f x))
    (hn : ∃ a, g a < f a) (hp : ∃ b, f b < g b) : Crossing f g := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hp
  have hc : IsClosed (zeros f g) := isClosed_eq hf hg
  have hne : (zeros f g).Nonempty := by
    obtain ⟨x,hx⟩ := intermediate_value_univ a b (hg.sub hf)
      (show (0:ℝ) ∈ Icc (g a - f a) (g b - f b) from ⟨by linarith,by linarith⟩)
    exact ⟨x,(sub_eq_zero.mp hx).symm⟩
  have hlow : BddBelow (zeros f g) := by
    refine ⟨a,fun x (hx : f x = g x) => ?_⟩
    by_contra! h
    have he : g x - f x ≤ g a - f a := hm h.le
    linarith
  have hupp : BddAbove (zeros f g) := by
    refine ⟨b,fun x (hx : f x = g x) => ?_⟩
    by_contra! h
    have he : g b - f b ≤ g x - f x := hm h.le
    linarith
  exact ⟨hm,⟨hc.csInf_mem hne hlow,fun _ hx => csInf_le hlow hx⟩,
    ⟨hc.csSup_mem hne hupp,fun _ hx => le_csSup hupp hx⟩⟩

theorem Crossing.left_iff (h : Crossing f g) (x : ℝ) :
    leftShock f g ≤ x ↔ f x ≤ g x := by
  have he : f (leftShock f g) = g (leftShock f g) := h.left.1
  constructor
  · intro hx
    have hm := h.mono hx
    dsimp at hm
    linarith
  · intro hx
    by_contra! hlt
    have hm := h.mono hlt.le
    dsimp at hm
    exact hlt.not_ge (h.left.2 (show f x = g x by linarith))

theorem Crossing.right_iff (h : Crossing f g) (x : ℝ) :
    x ≤ rightShock f g ↔ g x ≤ f x := by
  have he : f (rightShock f g) = g (rightShock f g) := h.right.1
  constructor
  · intro hx
    have hm := h.mono hx
    dsimp at hm
    linarith
  · intro hx
    by_contra! hlt
    have hm := h.mono hlt.le
    dsimp at hm
    exact hlt.not_ge (h.right.2 (show f x = g x by linarith))

theorem Crossing.interval (h : Crossing f g) :
    zeros f g = Icc (leftShock f g) (rightShock f g) := by
  ext x
  exact (le_antisymm_iff.trans (and_congr (h.left_iff x).symm (h.right_iff x).symm) :
    f x = g x ↔ _)

abbrev Field := ℝ → ℝ → ℝ → ℝ → ℝ
def flow (L : Field) (s t : ℝ) (f : ℝ → ℝ) :=
  evolve L (fun x => (f x : EReal)) s t

variable {L : Field} {s t : ℝ}

def Maximizes (L : Field) (s t : ℝ) (f : ℝ → ℝ) :=
  HasExits L (fun x => (f x : EReal)) s t

theorem Maximizes.spec (h : Maximizes L s t f) (x : ℝ) :
    (∃ y, f y + L y s x t = flow L s t f x) ∧
    ∀ y, f y + L y s x t ≤ flow L s t f x := by
  obtain ⟨y,hy⟩ := h x
  obtain ⟨z,hz,hval,hmax⟩ := value_at_exit hy
  have he : f y = z := by exact_mod_cast hz
  subst z
  exact ⟨⟨y,hval.symm⟩,fun u => hmax u (f u) le_rfl⟩

/-- Equation (1.2), with unrestricted input path and arbitrary initial time. -/
def competition (L : Field) (s t p : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  sSup ((fun y => F y + L y s x t) '' Ici p) -
  sSup ((fun y => F y + L y s x t) '' Iic p)

def leftInterface (L : Field) (s t p : ℝ) (F : ℝ → ℝ) :=
  sInf {x | 0 ≤ competition L s t p F x}

def rightInterface (L : Field) (s t p : ℝ) (F : ℝ → ℝ) :=
  sSup {x | competition L s t p F x ≤ 0}

/-- The favored half wins precisely when its unrestricted branch wins.
Strict dominance on the complement handles ties at the output. -/
private theorem half_comparison (hf : Maximizes L s t f) (hg : Maximizes L s t g)
    (x : ℝ) (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : ∀ y ∈ A, g y ≤ f y) (hB : ∀ y ∈ B, f y ≤ g y)
    (ha' : ∀ y ∉ A, f y ≤ g y) (hb' : ∀ y ∉ B, g y < f y) :
    sSup ((fun y => max (f y) (g y) + L y s x t) '' A) ≤
      sSup ((fun y => max (f y) (g y) + L y s x t) '' B) ↔
    flow L s t f x ≤ flow L s t g x := by
  let F := fun y => max (f y) (g y) + L y s x t
  obtain ⟨⟨u,hu⟩,hfu⟩ := hf.spec x
  obtain ⟨⟨v,hv⟩,hgv⟩ := hg.spec x
  have h₁ : flow L s t f x ∈ upperBounds (F '' A) := by
    rintro _ ⟨y,hy,rfl⟩
    dsimp [F]
    rw [max_eq_left (hA y hy)]
    exact hfu y
  have h₂ : flow L s t g x ∈ upperBounds (F '' B) := by
    rintro _ ⟨y,hy,rfl⟩
    dsimp [F]
    rw [max_eq_right (hB y hy)]
    exact hgv y
  constructor
  · intro h
    by_contra! hlt
    have hmu : u ∈ A := by
      by_contra hn
      linarith [ha' u hn,hgv u]
    have hlo := le_csSup (show BddAbove (F '' A) from ⟨_,h₁⟩) (mem_image_of_mem F hmu)
    have hhi := csSup_le (hb.image F) (fun _ hy => h₂ hy)
    have hm := hlo.trans (h.trans hhi)
    have huf : f u + L u s x t ≤ F u := add_le_add (le_max_left _ _) le_rfl
    exact hlt.not_ge (hu ▸ huf.trans hm)
  · intro h
    have hmv : v ∈ B := by
      by_contra hn
      linarith [hb' v hn,hfu v]
    have hlo := le_csSup (show BddAbove (F '' B) from ⟨_,h₂⟩) (mem_image_of_mem F hmv)
    refine (csSup_le (ha.image F) (fun _ hy => h₁ hy)).trans (h.trans ?_)
    rw [← hv]
    exact le_trans (add_le_add (le_max_right _ _) le_rfl) hlo

/-- Proposition 2.3, pathwise for any kernel admitting maximizing exits
and crossings before and after evolution. -/
theorem interfaces (h : Crossing f g) (hf : Maximizes L s t f) (hg : Maximizes L s t g)
    (ht : Crossing (flow L s t f) (flow L s t g)) :
    leftShock (flow L s t f) (flow L s t g) =
      leftInterface L s t (leftShock f g) (fun x => max (f x) (g x)) ∧
    rightShock (flow L s t f) (flow L s t g) =
      rightInterface L s t (rightShock f g) (fun x => max (f x) (g x)) := by
  have hp : leftShock f g ≤ rightShock f g := h.left.2 h.right.1
  constructor
  · unfold leftInterface
    conv_lhs => rw [← csInf_Ici (a := leftShock (flow L s t f) (flow L s t g))]
    congr 1
    ext x
    simp only [mem_Ici,mem_ofPred_eq,competition,sub_nonneg,ht.left_iff]
    symm
    exact half_comparison hf hg x _ _ nonempty_Iic nonempty_Ici
      (fun y hy => (h.right_iff y).mp (le_trans hy hp))
      (fun y hy => (h.left_iff y).mp hy)
      (fun y hy => (h.left_iff y).mp (le_of_not_ge hy))
      (fun y hy => lt_of_not_ge fun hle => hy ((h.left_iff y).mpr hle))
  · unfold rightInterface
    conv_lhs => rw [← csSup_Iic (a := rightShock (flow L s t f) (flow L s t g))]
    congr 1
    ext x
    simp only [mem_Iic,mem_ofPred_eq,competition,sub_nonpos,ht.right_iff]
    symm
    simp_rw [max_comm (f _) (g _)]
    exact half_comparison hg hf x _ _ nonempty_Ici nonempty_Iic
      (fun y hy => (h.left_iff y).mp (le_trans hp hy))
      (fun y hy => (h.right_iff y).mp hy)
      (fun y hy => (h.right_iff y).mp (le_of_not_ge hy))
      (fun y hy => lt_of_not_ge fun hge => hy ((h.right_iff y).mpr hge))

theorem flow_max (hf : Maximizes L s t f) (hg : Maximizes L s t g) (x : ℝ) :
    flow L s t (fun u => max (f u) (g u)) x = max (flow L s t f x) (flow L s t g x) := by
  obtain ⟨⟨u,hu⟩,hfu⟩ := hf.spec x
  obtain ⟨⟨v,hv⟩,hgv⟩ := hg.spec x
  let m := max (flow L s t f x) (flow L s t g x)
  let F := fun y => max (f y) (g y)
  have hb (y : ℝ) : F y + L y s x t ≤ m := by
    dsimp [F,m]
    rcases le_total (f y) (g y) with hy|hy
    · rw [max_eq_right hy]
      exact (hgv y).trans (le_max_right _ _)
    · rw [max_eq_left hy]
      exact (hfu y).trans (le_max_left _ _)
  obtain ⟨y,hy⟩ : ∃ y, F y + L y s x t = m := by
    rcases le_total (flow L s t f x) (flow L s t g x) with h|h
    · refine ⟨v,le_antisymm (hb v) ?_⟩
      dsimp [m,F]
      rw [max_eq_right h,← hv]
      exact add_le_add (le_max_right _ _) le_rfl
    · refine ⟨u,le_antisymm (hb u) ?_⟩
      dsimp [m,F]
      rw [max_eq_left h,← hu]
      exact add_le_add (le_max_left _ _) le_rfl
  have he : IsExitPoint (fun y => (F y : EReal)) (fun z => L z s x t) y := by
    refine ⟨F y,rfl,fun z w hw => ?_⟩
    exact (add_le_add (EReal.coe_le_coe_iff.mp hw) le_rfl).trans ((hb z).trans_eq hy.symm)
  obtain ⟨w,hw,hval,_⟩ := value_at_exit he
  exact hval.trans ((congrArg (· + L y s x t) (EReal.coe_eq_coe_iff.mp hw).symm).trans hy)

end Shocks
