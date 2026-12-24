import Shocks.Wedge

/-! Theorem 1.4(ii) in terms of the one-point law of the flat KPZ fixed point. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
noncomputable section
namespace Shocks

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {l : Filter ι} [l.IsCountablyGenerated]

/-- Law at the origin after one unit of KPZ evolution from height zero. -/
def unitFlatLaw (P : ProbabilityMeasure LandscapeField) : ProbabilityMeasure ℝ :=
  ⟨P.toMeasure.map (fun g => path (flat (continuumLandscapeSlab 0 1 one_pos g)) 0), by
    have hm : Measurable (fun T => path (flat T) 0) :=
      ((continuous_eval_const 0).comp continuous_path).measurable.comp measurable_flat
    exact (Measure.isProbabilityMeasure_map_iff
      (hm.comp (measurable_slab one_pos)).aemeasurable).mpr inferInstance⟩

/-- The measurable one-step construction agrees with the variational fixed point. -/
theorem unitFlatLaw_eq_flow (hp : IsDirectedLandscapeLaw P) :
    (unitFlatLaw P).toMeasure =
      P.toMeasure.map (fun g => flow (landscapeValue g) 0 1 (fun _ => 0) 0) := by
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  apply Measure.map_congr
  filter_upwards [hc] with g hg
  change path (step (continuumLandscapeSlab 0 1 one_pos g) (constantProfile 0)) 0 = _
  rw [step_eq hg one_pos]
  rfl

/-- The unit slab has the sheet law used in the independent peak limit. -/
theorem unitFlatLaw_eq (h : IsContinuumLandscapeLaw σ P) :
    unitFlatLaw P = ⟨flatLaw σ, inferInstance⟩ := by
  have hm : Measurable (fun T => path (flat T) 0) :=
    ((continuous_eval_const 0).comp continuous_path).measurable.comp measurable_flat
  apply ProbabilityMeasure.toMeasure_injective
  exact ((hasLaw_map hm.aemeasurable).comp (unit_slab h)).map_eq

/-- For the deterministic wedge the scaled width vanishes in probability.
Both scaled endpoints converge in law to the difference of two independent
unit-time flat heights divided by 4θ. -/
theorem theorem_1_4_ii (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) {T : ι → ℝ} (ht : ∀ i, 0 < T i)
    (hT : Tendsto T l atTop) {θ : ℝ} (hθ : 0 < θ) :
    let f := fun x : ℝ => 2*θ*|x|
    let u := fun i ω => rightInterface (landscapeValue (L ω)) 0 (T i) 0 f
    let v := fun i ω => leftInterface (landscapeValue (L ω)) 0 (T i) 0 f
    let c := fun i => ((T i)^((1:ℝ)/3))⁻¹
    let μ := (unitFlatLaw P).toMeasure
    let Z := fun z : ℝ × ℝ => (z.1 - z.2) / (4*θ)
    TendstoInMeasure Q (fun i ω => c i * (u i ω - v i ω)) l 0 ∧
    TendstoInDistribution (fun i ω => c i * u i ω) l Z (fun _ => Q) (μ.prod μ) ∧
    TendstoInDistribution (fun i ω => c i * v i ω) l Z (fun _ => Q) (μ.prod μ) := by
  obtain ⟨σ,hσ,h⟩ := hp
  rw [unitFlatLaw_eq h]
  obtain ⟨ha,hb,hc⟩ := wedge_eq hθ
  have H := flat_interface_limit hσ h hl ht hT hθ
  simp only [upperFront,lowerFront,ha,hb,hc,neg_sub] at H
  exact H

end Shocks
end
