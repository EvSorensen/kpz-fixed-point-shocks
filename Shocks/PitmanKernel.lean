import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Algebra behind the Brownian reflection calculation in Proposition D.1.
The current transformed height is r, the driving coordinate is u, the
next increment is x, and m is the supremum of that increment path. -/

open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Shocks

def nextPitman (r u x m : ℝ) := 2 * max ((r+u)/2) (u+m) - (u+x)

def cutEndpoint (r R v : ℝ) := min r (v+R-r)

theorem nextPitman_event (r u x m R : ℝ) :
    nextPitman r u x m ≤ R ↔ u ≤ u+x+R-r ∧ m ≤ (R+(u+x))/2-u := by
  unfold nextPitman
  rw [sub_le_iff_le_add,← le_div_iff₀' (by norm_num : (0:ℝ) < 2),max_le_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem pitman_endpoint_bounds {r u x m R : ℝ} (hu : -r ≤ u)
    (hx : x ≤ m) (he : nextPitman r u x m ≤ R) : u+x ∈ Icc (-R) R := by
  rw [nextPitman_event] at he
  constructor <;> linarith [he.1,he.2]

theorem pitman_cut {r R v : ℝ} (hr : 0 ≤ r) (hv : -R ≤ v) :
    -r ≤ cutEndpoint r R v ∧ cutEndpoint r R v ≤ (R+v)/2 := by
  unfold cutEndpoint
  refine ⟨le_min (by linarith) (by linarith),?_⟩
  rcases le_total r (v+R-r) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Averaging the difference of the free and reflected kernels cancels
the dependence on which constraint supplied the upper integration limit.
The primitive F is taken from zero, so it is odd for an even density. -/
theorem pitman_primitive (F : ℝ → ℝ) (ho : ∀ x, F (-x) = -F x) (r R v : ℝ) :
    (F (v+r) - F (v-cutEndpoint r R v)) -
      (F (R+r) - F (R-cutEndpoint r R v)) =
    (F (R-r) - F (R+r)) - (F (|v|-r) - F (|v|+r)) := by
  have hh : F (|v|-r) - F (|v|+r) = F (v-r) - F (v+r) := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,show -v-r = -(v+r) by ring,show -v+r = -(v-r) by ring,ho,ho]
      ring
  rw [hh]
  unfold cutEndpoint
  rcases le_total r (v+R-r) with h|h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h,show v-(v+R-r) = -(R-r) by ring,show R-(v+R-r) = -(v-r) by ring,ho,ho]
    ring

theorem pitman_reflection_integral {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) (r R v : ℝ) :
    (∫ u in -r..cutEndpoint r R v, f (v-u) - f (R-u)) =
      ∫ s in |v|..R, f (s-r) - f (s+r) := by
  let F := fun x => ∫ y in (0:ℝ)..x, f y
  have hd (a b : ℝ) : (∫ y in a..b, f y) = F b - F a := by
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b))
  have ho (x : ℝ) : F (-x) = -F x := by
    have hh := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
    simp only [he,neg_zero] at hh
    unfold F
    rw [intervalIntegral.integral_symm,← hh]
  rw [intervalIntegral.integral_sub (by exact (show Continuous (fun u => f (v-u)) by fun_prop).intervalIntegrable _ _)
    (by exact (show Continuous (fun u => f (R-u)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub (by exact (show Continuous (fun s => f (s-r)) by fun_prop).intervalIntegrable _ _)
    (by exact (show Continuous (fun s => f (s+r)) by fun_prop).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,
    sub_neg_eq_add,sub_neg_eq_add,hd,hd,hd,hd]
  linarith only [pitman_primitive F ho r R v]

end Shocks
end
