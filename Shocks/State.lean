import StationaryHorizon.ExitOrder
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open Set Filter Topology

noncomputable section
namespace Shocks

/-- The one-sided growth condition (1.7). There is no lower growth restriction. -/
def Admissible (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℝ, ∀ x, f x - a * x ^ 2 ≤ B

def cap (f : ℝ → ℝ) (a : ℝ) : ℝ := ⨆ x : ℝ, f x - a * x ^ 2

variable {f : ℝ → ℝ} {a : ℝ}

theorem Admissible.le_cap (hf : Admissible f) (ha : 0 < a) (x : ℝ) :
    f x - a * x ^ 2 ≤ cap f a := by
  obtain ⟨B,hB⟩ := hf a ha
  exact le_ciSup (show BddAbove (range (fun y => f y - a * y ^ 2)) from
    ⟨B,by rintro _ ⟨y,rfl⟩; exact hB y⟩) x

theorem cap_le {B : ℝ} (h : ∀ x, f x - a * x ^ 2 ≤ B) : cap f a ≤ B :=
  ciSup_le h

/-- An upper bound at a smaller penalty localizes all scores above a threshold. -/
theorem localize {b : ℝ} (h : b < a) (B m : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → B + b*x^2 - a*x^2 < m := by
  let R := max 1 ((B-m)/(a-b))
  refine ⟨R, le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  have h₁ : 1 < |x| := (le_max_left _ _).trans_lt hx
  have h₂ : (B-m)/(a-b) < |x| := (le_max_right _ _).trans_lt hx
  have h₃ : |x| ≤ x^2 := by nlinarith [sq_abs x]
  have h₄ := (div_lt_iff₀ (sub_pos.mpr h)).mp (h₂.trans_le h₃)
  linarith

def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem small_weight (ha : 0 < a) : ∃ n, weight n < a :=
  exists_nat_one_div_lt ha

abbrev Ambient := C(ℝ, ℝ) × (ℕ → ℝ)

/-- Record countably many parabolic suprema along with the continuous path. -/
def graph : Set Ambient :=
  {p | Admissible p.1 ∧ ∀ n, cap p.1 (weight n) = p.2 n}

abbrev CFP := ↥graph

/-- Lemma C.1, the implication requiring control at infinity. -/
theorem cap_tendsto {u : ℕ → C(ℝ, ℝ)} {g : C(ℝ, ℝ)}
    (hu : Tendsto u atTop (𝓝 g)) (h : ∀ i, Admissible (u i)) (hg : Admissible g)
    (hb : ∀ b : ℝ, 0 < b → ∃ B, ∀ i x, u i x - b*x^2 ≤ B)
    (ha : 0 < a) : Tendsto (fun i => cap (u i) a) atTop (𝓝 (cap g a)) := by
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun r hr => ?_⟩
  · obtain ⟨x,hx⟩ : ∃ x, l < g x - a*x^2 := by
      by_contra! hn
      exact hl.not_ge (cap_le hn)
    have ht : Tendsto (fun i => u i x - a*x^2) atTop (𝓝 (g x - a*x^2)) :=
      (((continuous_eval_const x).tendsto g).comp hu).sub_const _
    filter_upwards [ht.eventually (Ioi_mem_nhds hx)] with i hi
    exact lt_of_lt_of_le hi ((h i).le_cap ha x)
  · obtain ⟨s,hs,hs'⟩ := exists_between hr
    obtain ⟨B,hB⟩ := hb (a/2) (by linarith)
    obtain ⟨R,_,hR⟩ := localize (show a/2 < a by linarith) B s
    have ht := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hu
      (Icc (-R) R) isCompact_Icc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (sub_pos.mpr hs)] with i hi
    refine lt_of_le_of_lt (cap_le (fun x => ?_)) hs'
    by_cases hx : |x| ≤ R
    · have hd := hi x (abs_le.mp hx)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1,(abs_lt.mp hd).2,hg.le_cap ha x]
    · linarith [hB i x,hR x (lt_of_not_ge hx)]

theorem isClosed_graph : IsClosed graph := by
  apply isSeqClosed_iff_isClosed.mp
  intro u p hmem hlim
  have hf : Tendsto (fun i => (u i).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hc (n : ℕ) : Tendsto (fun i => (u i).2 n) atTop (𝓝 (p.2 n)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto p).comp hlim) n
  have hb (a : ℝ) (ha : 0 < a) : ∃ B, ∀ i x, (u i).1 x - a*x^2 ≤ B := by
    obtain ⟨n,hn⟩ := small_weight ha
    obtain ⟨B,hB⟩ := (hc n).bddAbove_range
    refine ⟨B,fun i x => ?_⟩
    have hu := (hmem i).1.le_cap (weight_pos n) x
    rw [(hmem i).2 n] at hu
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg x)] :
      (u i).1 x - a*x^2 ≤ (u i).2 n) (hB (mem_range_self i))
  have hp : Admissible p.1 := by
    intro a ha
    obtain ⟨B,hB⟩ := hb a ha
    refine ⟨B,fun x => ?_⟩
    have ht : Tendsto (fun i => (u i).1 x - a*x^2) atTop (𝓝 (p.1 x - a*x^2)) :=
      (((continuous_eval_const x).tendsto p.1).comp hf).sub_const _
    exact le_of_tendsto ht (Eventually.of_forall fun i => hB i x)
  refine ⟨hp,fun n => ?_⟩
  apply tendsto_nhds_unique (cap_tendsto hf (fun i => (hmem i).1) hp hb (weight_pos n))
  exact (hc n).congr (fun i => ((hmem i).2 n).symm)

instance polishCFP : PolishSpace CFP := isClosed_graph.polishSpace

end Shocks
