import Shocks.HeightCLT
import PathLaws.Convergence.FiniteLowerRectangleWeakLimit

/-! Independence in the limit from mixing and fixed one-dimensional laws. -/

open MeasureTheory ProbabilityTheory PathLaws Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

def twoPoints (x y : ℝ) (i : Fin 2) := if i = 0 then x else y

theorem measurable_twoPoints {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun ω => twoPoints (X ω) (Y ω)) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem twoPoints_rectangle (x y : ℝ) (a : Fin 2 → ℝ) :
    twoPoints x y ∈ Set.pi univ (fun i => Iic (a i)) ↔ x ≤ a 0 ∧ y ≤ a 1 := by
  constructor
  · exact fun h => ⟨h 0 (mem_univ _),h 1 (mem_univ _)⟩
  · intro h i _
    fin_cases i
    · exact h.1
    · exact h.2

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X Y : ι → Ω → ℝ}

omit [IsProbabilityMeasure Q] in
theorem tight_twoPoints (hx : ∀ i, HasLaw (X i) ν Q) (hy : ∀ i, HasLaw (Y i) ν Q)
    (hm : ∀ i, Measurable (fun ω => twoPoints (X i ω) (Y i ω))) :
    IsTightMeasureSet (range fun i => Q.map (fun ω => twoPoints (X i ω) (Y i ω))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K,hk,hu⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν)) _ (ENNReal.half_pos hε.ne')
  have he := hu ν (mem_singleton _)
  have hc := isCompact_univ_pi (fun _ : Fin 2 => hk)
  refine ⟨_,hc,?_⟩
  rintro _ ⟨i,rfl⟩
  rw [Measure.map_apply (hm i) hc.measurableSet.compl]
  have h₁ : Q {ω | X i ω ∉ K} ≤ ε/2 :=
    ((hx i).measure_eq (p := fun x => x ∉ K) hk.measurableSet.compl).trans_le he
  have h₂ : Q {ω | Y i ω ∉ K} ≤ ε/2 :=
    ((hy i).measure_eq (p := fun x => x ∉ K) hk.measurableSet.compl).trans_le he
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (ENNReal.add_halves ε)))
  intro ω hw
  by_contra hn
  apply hw
  intro j _
  fin_cases j
  · exact Classical.byContradiction fun h => hn (Or.inl h)
  · exact Classical.byContradiction fun h => hn (Or.inr h)

/-- A joint limit for two observables with a common fixed law.
Atoms are allowed in that law. -/
theorem joint_limit {l : Filter ι} [l.IsCountablyGenerated]
    (hx : ∀ i, HasLaw (X i) ν Q) (hy : ∀ i, HasLaw (Y i) ν Q)
    (hm : ∀ i, Measurable (fun ω => twoPoints (X i ω) (Y i ω)))
    (hmix : ∀ x y : ℝ, Tendsto (fun i => Q.real {ω | X i ω ≤ x ∧ Y i ω ≤ y}) l
      (𝓝 (ν.real (Iic x) * ν.real (Iic y)))) :
    TendstoInDistribution (fun i ω => twoPoints (X i ω) (Y i ω)) l
      (fun z : ℝ × ℝ => twoPoints z.1 z.2) (fun _ => Q) (ν.prod ν) := by
  let F := fun i ω => twoPoints (X i ω) (Y i ω)
  let G := fun z : ℝ × ℝ => twoPoints z.1 z.2
  have hg : Measurable G := measurable_twoPoints measurable_fst measurable_snd
  let P : ProbabilityMeasure Ω := ⟨Q,inferInstance⟩
  let R : ProbabilityMeasure (ℝ × ℝ) := ⟨ν.prod ν,inferInstance⟩
  let M i := P.map (F i)
  let N := R.map G
  refine ⟨fun i => (hm i).aemeasurable,hg.aemeasurable,?_⟩
  change Tendsto M l (𝓝 N)
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have ht : IsTightMeasureSet (range (fun n => (M (u n)).toMeasure)) :=
    tight_twoPoints (fun n => hx (u n)) (fun n => hy (u n)) (fun n => hm (u n))
  let S (a : Fin 2 → ℝ) := Set.pi univ (fun j => Iic (a j))
  have hh (a : Fin 2 → ℝ) : Tendsto (fun n => (M (u n)).toMeasure (S a)) atTop
      (𝓝 (N.toMeasure (S a))) := by
    have hS : MeasurableSet (S a) := (isClosed_set_pi (i := univ) (s := fun j => Iic (a j)) fun _ _ => isClosed_Iic).measurableSet
    have he (i : ι) : (M i).toMeasure (S a) = Q {ω | X i ω ≤ a 0 ∧ Y i ω ≤ a 1} := by
      rw [show (M i).toMeasure = Q.map (F i) from rfl,Measure.map_apply (hm i) hS]
      congr 1
      ext ω
      exact twoPoints_rectangle _ _ _
    have hN : N.toMeasure (S a) = ν (Iic (a 0)) * ν (Iic (a 1)) := by
      rw [show N.toMeasure = (ν.prod ν).map G from rfl,Measure.map_apply hg hS,← Measure.prod_prod]
      congr 1
      ext z
      exact twoPoints_rectangle _ _ _
    apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp
    simp only [he,hN,ENNReal.toReal_mul]
    exact (hmix _ _).comp hu
  obtain ⟨V,hV,hc⟩ := exists_tendsto_probabilityMeasure_of_lower_rectangles
    (M ∘ u) (fun a => N.toMeasure (S a)) ht hh
  have he := probabilityMeasure_eq_of_common_continuity_rectangles N V (fun a _ hv => hc a hv)
  exact he.symm ▸ hV

end Shocks
end
