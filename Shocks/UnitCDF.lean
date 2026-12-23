import Shocks.JointLimit

/-! A criterion for weak convergence of probability measures supported
on the unit interval. -/

open MeasureTheory ProbabilityTheory PathLaws Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

theorem unit_cdf_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (P : ι → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (hs : ∀ i, ∀ᵐ x ∂(P i).toMeasure, x ∈ Icc 0 1)
    (hp : ∀ a, Tendsto (fun i => (P i).toMeasure (Iic a)) l (𝓝 (Q.toMeasure (Iic a)))) :
    Tendsto P l (𝓝 Q) := by
  let f := fun (x : ℝ) (_ : Fin 1) => x
  let g := fun (p : Fin 1 → ℝ) => p 0
  have hf : Continuous f := continuous_pi fun _ => continuous_id
  have hg : Continuous g := continuous_apply _
  let M := fun i => (P i).map f
  let N := Q.map f
  have he (μ : ProbabilityMeasure ℝ) : (μ.map f).map g = μ := by
    apply Subtype.ext
    change (μ.toMeasure.map f).map g = μ.toMeasure
    rw [Measure.map_map hg.measurable hf.measurable,show g ∘ f = id from rfl,Measure.map_id]
  suffices h : Tendsto M l (𝓝 N) by
    simpa only [M,N,he] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous M N h hg
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have ht : IsTightMeasureSet (range (fun n => (M (u n)).toMeasure)) := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    have hc := isCompact_univ_pi (fun _ : Fin 1 => (isCompact_Icc (a := (0:ℝ)) (b := 1)))
    refine ⟨_,hc,?_⟩
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [show (M (u n)).toMeasure = (P (u n)).toMeasure.map f from rfl,
      Measure.map_apply hf.measurable hc.measurableSet.compl]
    refine le_trans ?_ (show 0 ≤ ε from zero_le)
    have ha : ∀ᵐ x ∂(P (u n)).toMeasure, f x ∈ Set.pi univ (fun _ => Icc (0:ℝ) 1) :=
      (hs (u n)).mono fun x hx _ _ => hx
    exact le_of_eq (ae_iff.mp ha)
  let S (a : Fin 1 → ℝ) := Set.pi univ (fun j => Iic (a j))
  have hm (μ : ProbabilityMeasure ℝ) (a : Fin 1 → ℝ) :
      (μ.map f).toMeasure (S a) = μ.toMeasure (Iic (a 0)) := by
    have hS : MeasurableSet (S a) :=
      (isClosed_set_pi (i := univ) (s := fun j => Iic (a j)) fun _ _ => isClosed_Iic).measurableSet
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hf.measurable hS]
    congr 1
    ext x
    exact ⟨fun h => h 0 (mem_univ _),fun h j _ => by fin_cases j; exact h⟩
  have hh (a : Fin 1 → ℝ) : Tendsto (fun n => (M (u n)).toMeasure (S a)) atTop
      (𝓝 (N.toMeasure (S a))) := by
    simp only [M,N,hm]
    exact (hp _).comp hu
  obtain ⟨V,hV,hc⟩ := exists_tendsto_probabilityMeasure_of_lower_rectangles
    (M ∘ u) (fun a => N.toMeasure (S a)) ht hh
  have eq := probabilityMeasure_eq_of_common_continuity_rectangles N V (fun a _ hv => hc a hv)
  exact eq.symm ▸ hV

end Shocks
end
