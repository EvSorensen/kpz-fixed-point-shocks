import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Mass transport for marked crossings. After integrating the level
against Lebesgue measure, the input and output crossings can be counted
in the same unit interval, regardless of their random displacement. -/

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure Ω'}

theorem level_preserving [SFinite μ] {f : Ω → Ω'} (hf : MeasurePreserving f μ ν)
    {d : Ω → ℝ} (hd : Measurable d) :
    MeasurePreserving (fun p : Ω × ℝ => (f p.1,p.2 - d p.1))
      (μ.prod volume) (ν.prod volume) := by
  apply hf.skew_product (g := fun ω a => a-d ω) (measurable_snd.sub (hd.comp measurable_fst))
  exact .of_forall fun ω => by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-d ω)).map_eq

theorem count_cells {x : Ω → ℝ} (hx : Measurable x) {A : Set Ω} (ha : MeasurableSet A) :
    μ A = ∑' n : ℤ, μ {ω | ω ∈ A ∧ ⌊x ω⌋ = n} := by
  let B := fun n : ℤ => {ω | ω ∈ A ∧ ⌊x ω⌋ = n}
  have hm (n : ℤ) : MeasurableSet (B n) :=
    ha.inter (measurableSet_eq_fun hx.floor measurable_const)
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.2.symm.trans hj.2)
  have he : (⋃ n, B n) = A := by ext; simp [B]
  exact (congrArg μ he.symm).trans (measure_iUnion hd hm)

/-- The two locations can be arbitrarily far apart. Only stationarity
under integer shifts of the two locations and their common mark is used. -/
theorem marked_transport {x y : Ω → ℝ} {W : Ω → E}
    (hx : Measurable x) (hy : Measurable y) (hw : Measurable W)
    (h : ∀ n : ℤ, ∃ τ : Ω → Ω, MeasurePreserving τ μ μ ∧ ∀ᵐ ω ∂μ,
      x (τ ω) = x ω - n ∧ y (τ ω) = y ω - n ∧ W (τ ω) = W ω) :
    (μ.restrict {ω | ⌊x ω⌋ = 0}).map W = (μ.restrict {ω | ⌊y ω⌋ = 0}).map W := by
  ext s hs
  rw [Measure.map_apply hw hs,Measure.map_apply hw hs,
    Measure.restrict_apply (hw hs),Measure.restrict_apply (hw hs)]
  have ha := (hw hs).inter (measurableSet_eq_fun hx.floor (measurable_const (a := (0:ℤ))))
  have hb := (hw hs).inter (measurableSet_eq_fun hy.floor (measurable_const (a := (0:ℤ))))
  rw [count_cells hy ha,count_cells hx hb,← (Equiv.neg ℤ).tsum_eq
    (fun n : ℤ => μ {ω | ω ∈ W ⁻¹' s ∩ {ω | ⌊y ω⌋ = 0} ∧ ⌊x ω⌋ = n})]
  apply tsum_congr
  intro n
  obtain ⟨τ,hτ,ht⟩ := h n
  have hB : MeasurableSet {ω | ω ∈ W ⁻¹' s ∩ {ω | ⌊y ω⌋ = 0} ∧ ⌊x ω⌋ = (Equiv.neg ℤ) n} :=
    hb.inter (measurableSet_eq_fun hx.floor measurable_const)
  rw [← hτ.measure_preimage hB.nullMeasurableSet]
  apply measure_congr
  filter_upwards [ht] with ω he
  simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,he.1,he.2.1,he.2.2,
    Int.floor_sub_intCast,Equiv.neg_apply]
  apply propext
  constructor
  · rintro ⟨⟨hw',hx'⟩,hy'⟩
    exact ⟨⟨hw',by omega⟩,by omega⟩
  · rintro ⟨⟨hw',hy'⟩,hx'⟩
    exact ⟨⟨hw',by omega⟩,by omega⟩

end Shocks
end
