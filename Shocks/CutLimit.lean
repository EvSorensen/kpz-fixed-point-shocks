import Shocks.CellFactor

/-! Pass from deterministic cells to a cut of continuous processes. -/

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped ENNReal
noncomputable section
namespace Shocks

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  [TopologicalSpace E] [TopologicalSpace F]
  [BorelSpace (E × F)] [HasOuterApproxClosed (E × F)]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure F} [IsProbabilityMeasure ν]
  {τ : Ω → ℝ} {X : ℝ → Ω → E} {Y : ℝ → Ω → F}

theorem CellFactor.at_cut (h : CellFactor P ν τ X Y)
    (hτ : Measurable τ) (h₀ : ∀ᵐ ω ∂P, 0 ≤ τ ω)
    (hx : Measurable (uncurry X)) (hy : Measurable (uncurry Y))
    (cx : ∀ ω, Continuous fun t => X t ω) (cy : ∀ ω, Continuous fun t => Y t ω) :
    P.map (fun ω => (cutEval τ X ω,cutEval τ Y ω)) = (P.map (cutEval τ X)).prod ν := by
  let Z := fun n => cutEval (gridCut n ∘ τ) X
  let W := fun n => cutEval (gridCut n ∘ τ) Y
  let V := fun n ω => (Z n ω,W n ω)
  let U := fun n => Prod.map (Z n) (id : F → F)
  have hz (n) : Measurable (Z n) := measurable_cutEval ((measurable_gridCut n).comp hτ) hx
  have hw (n) : Measurable (W n) := measurable_cutEval ((measurable_gridCut n).comp hτ) hy
  have hu (n) : MeasurePreserving (U n) (P.prod ν) ((P.map (Z n)).prod ν) :=
    (show MeasurePreserving (Z n) P _ from ⟨hz n,rfl⟩).prod (MeasurePreserving.id ν)
  have hu' : MeasurePreserving (Prod.map (cutEval τ X) (id : F → F))
      (P.prod ν) ((P.map (cutEval τ X)).prod ν) :=
    (show MeasurePreserving (cutEval τ X) P _ from ⟨measurable_cutEval hτ hx,rfl⟩).prod
      (MeasurePreserving.id ν)
  have hv := tendstoInDistribution_of_ae_tendsto (l := atTop) (X := V) (μ' := P)
    (fun n => ((hz n).prodMk (hw n)).aemeasurable)
    (((measurable_cutEval hτ hx).prodMk (measurable_cutEval hτ hy)).aemeasurable)
    (h₀.mono fun ω ho => (((cx ω).tendsto (τ ω)).comp (gridCut_tendsto ho)).prodMk_nhds
      (((cy ω).tendsto (τ ω)).comp (gridCut_tendsto ho)))
  have h₁ : ∀ᵐ p ∂P.prod ν, 0 ≤ τ p.1 := measurePreserving_fst.quasiMeasurePreserving.ae h₀
  have ht := tendstoInDistribution_of_ae_tendsto (l := atTop) (X := U)
    (fun n => (hu n).measurable.aemeasurable) hu'.measurable.aemeasurable
    (h₁.mono fun p ho => (((cx p.1).tendsto (τ p.1)).comp (gridCut_tendsto ho)).prodMk_nhds
      (tendsto_const_nhds (x := p.2)))
  refine Eq.trans ?_ hu'.map_eq
  refine tendstoInDistribution_unique V hv
    ⟨hv.forall_aemeasurable,hu'.measurable.aemeasurable,?_⟩
  exact ht.tendsto.congr fun n => Subtype.ext
    ((hu n).map_eq.trans (h.grid hτ h₀ hx hy n).symm)

end Shocks
end
