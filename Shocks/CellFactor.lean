import Shocks.GridCut

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped ENNReal
noncomputable section
namespace Shocks

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure F} [IsProbabilityMeasure ν]
  {τ : Ω → ℝ} {X : ℝ → Ω → E} {Y : ℝ → Ω → F}

theorem measurable_gridCut (n : ℕ) : Measurable (gridCut n) := by
  unfold gridCut
  fun_prop

def cutEval (τ : Ω → ℝ) (X : ℝ → Ω → E) (ω : Ω) := X (τ ω) ω

theorem measurable_cutEval (hτ : Measurable τ) (hx : Measurable (uncurry X)) :
    Measurable (cutEval τ X) :=
  hx.comp (hτ.prodMk measurable_id)

theorem CellFactor.grid (h : CellFactor P ν τ X Y)
    (hτ : Measurable τ) (h₀ : ∀ᵐ ω ∂P, 0 ≤ τ ω)
    (hx : Measurable (uncurry X)) (hy : Measurable (uncurry Y)) (n : ℕ) :
    P.map (fun ω => (cutEval (gridCut n ∘ τ) X ω,cutEval (gridCut n ∘ τ) Y ω)) =
      (P.map (cutEval (gridCut n ∘ τ) X)).prod ν := by
  let Z := cutEval (gridCut n ∘ τ) X
  let W := cutEval (gridCut n ∘ τ) Y
  have hz : Measurable Z := measurable_cutEval ((measurable_gridCut n).comp hτ) hx
  have hw : Measurable W := measurable_cutEval ((measurable_gridCut n).comp hτ) hy
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  symm
  apply Measure.prod_eq
  intro A B ha hb
  have hm : Measurable (fun ω => (Z ω,W ω)) := hz.prodMk hw
  rw [Measure.map_apply hm (ha.prod hb),Measure.map_apply hz ha,
    count_cut_cells P hτ n (hm (ha.prod hb)),count_cut_cells P hτ n (hz ha),
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro k
  let s := (k:ℝ)/(n+1:ℝ)
  let t := ((k:ℝ)+1)/(n+1:ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : s < t := div_lt_div_of_pos_right (lt_add_one _) (by positivity)
  have hg (ω : Ω) (he : ⌊τ ω*(n+1:ℝ)⌋₊ = k) : gridCut n (τ ω) = t := by
    unfold gridCut
    rw [he]
  refine Eq.trans ?_ ((h s t hs ht A ha B hb).trans ?_)
  · apply measure_congr
    filter_upwards [h₀] with ω hω
    apply propext
    simp only [mem_preimage,mem_prod,← gridCut_cell hω,s,t]
    exact and_congr_right fun he => by simp only [Z,W,cutEval,comp_apply,hg ω he,t]
  congr 1
  apply measure_congr
  filter_upwards [h₀] with ω hω
  apply propext
  simp only [mem_preimage,s,t,← gridCut_cell hω]
  exact and_congr_right fun he => by simp only [Z,cutEval,comp_apply,hg ω he,t]

end Shocks
end
