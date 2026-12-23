import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Positivity

/-! Recover independence at a random cut from rectangle identities
on deterministic cells. The observation time is rounded to the upper
endpoint so that the whole cell is in the past. -/

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped ENNReal
noncomputable section
namespace Shocks

def gridCut (n : ℕ) (x : ℝ) := ((⌊x*(n+1:ℝ)⌋₊:ℝ)+1)/(n+1:ℝ)

theorem gridCut_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => gridCut n x) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => x+1/((n:ℝ)+1)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    exact ((lt_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _)).le
  intro n
  unfold gridCut
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure F} [IsProbabilityMeasure ν]
  {τ : Ω → ℝ} {X : ℝ → Ω → E} {Y : ℝ → Ω → F}

def CellFactor (P : Measure Ω) (ν : Measure F) (τ : Ω → ℝ)
    (X : ℝ → Ω → E) (Y : ℝ → Ω → F) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s < t → ∀ A : Set E, MeasurableSet A → ∀ B : Set F, MeasurableSet B →
    P {ω | τ ω ∈ Ico s t ∧ X t ω ∈ A ∧ Y t ω ∈ B} =
      P {ω | τ ω ∈ Ico s t ∧ X t ω ∈ A} * ν B

theorem count_cut_cells (P : Measure Ω) (hτ : Measurable τ)
    (n : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    P A = ∑' k : ℕ, P {ω | ⌊τ ω*(n+1:ℝ)⌋₊ = k ∧ ω ∈ A} := by
  let D := fun k : ℕ => {ω | ⌊τ ω*(n+1:ℝ)⌋₊ = k ∧ ω ∈ A}
  have hm (k : ℕ) : MeasurableSet (D k) :=
    (measurableSet_eq_fun (hτ.mul_const _).nat_floor measurable_const).inter hA
  have hd : Pairwise (Disjoint on D) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.1.symm.trans hj.1)
  have he : (⋃ k, D k) = A := by ext; simp [D]
  exact (congrArg P he.symm).trans (measure_iUnion hd hm)

theorem gridCut_cell {n k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ⌊x*(n+1:ℝ)⌋₊ = k ↔ x ∈ Ico (k/(n+1:ℝ)) (((k:ℝ)+1)/(n+1:ℝ)) := by
  rw [Nat.floor_eq_iff (by positivity),mem_Ico,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]

end Shocks
end
