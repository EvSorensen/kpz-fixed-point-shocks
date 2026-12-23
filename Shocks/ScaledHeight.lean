import Shocks.AiryComparison
import Shocks.Wedge

/-! Transfer an attained maximum of a parabolically shifted Airy process
to the scaled height and the two independent limiting variables. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

variable {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}

theorem scaledHeight_inverse (x : ℝ) :
    scaledHeight (((4 : ℝ) ^ ((1 : ℝ)/3))⁻¹ * x) = x := by
  have he : (2:ℝ)^((2:ℝ)/3) = (4:ℝ)^((1:ℝ)/3) := by
    rw [show (4:ℝ) = (2:ℝ)^(2:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num [div_eq_mul_inv]
  rw [scaledHeight,he,mul_inv_cancel_left₀ (by positivity)]

theorem scaledHeight_of_maximum (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Y : Ω → C(ℝ,ℝ)} {M : Ω → ℝ} (hy : Measurable Y)
    (hc : ∀ ⦃k : ℕ⦄ (t : Fin k → ℝ), StrictMono t → ∀ b : Fin k → ℝ,
      (Q.map Y).real {f | ∀ i, f (t i) ≤ b i} = extendedCDF t b)
    (hm : ∀ᵐ ω ∂Q, IsGreatest (range fun x => Y ω x - x^2) (M ω))
    (hl : IdentDistrib M (fun x => ((4:ℝ)^((1:ℝ)/3))⁻¹ * x) Q ν) :
    MeasurePreserving scaledHeight (flatLaw σ) ν := by
  have he : flatLaw σ = Q.map M := by
    apply Measure.ext_of_Iic
    intro b
    have hh := flat_cdf_of_extended hσ h (Q.map Y) hc b
    rw [measureReal_def,measureReal_def] at hh
    rw [(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh,
      Measure.map_apply hy (closed_belowParabola b).measurableSet,
      Measure.map_apply_of_aemeasurable hl.aemeasurable_fst measurableSet_Iic]
    apply measure_congr
    filter_upwards [hm] with ω hω
    change (∀ x : ℝ, Y ω x ≤ b + x^2) = (M ω ≤ b)
    apply propext
    constructor
    · obtain ⟨x,hx⟩ := hω.1
      exact fun hb => hx ▸ sub_le_iff_le_add.mpr (hb x)
    · exact fun hb x => sub_le_iff_le_add.mp ((hω.2 (mem_range_self x)).trans hb)
  have hs : Measurable scaledHeight := by unfold scaledHeight; fun_prop
  refine ⟨hs,?_⟩
  rw [he,hl.map_eq,Measure.map_map hs (by fun_prop)]
  simp only [Function.comp_def,scaledHeight_inverse]
  exact Measure.map_id

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {L : Ω → LandscapeField} {l : Filter ι} [l.IsCountablyGenerated]

theorem wedge_limit_of_scaledHeight (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) {T : ι → ℝ} (ht : ∀ i, 0 < T i)
    (hT : Tendsto T l atTop) {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hs : MeasurePreserving scaledHeight (flatLaw σ) ν) :
    let f := fun x : ℝ => 2*θ*|x|
    let u := fun i ω => rightInterface (landscapeValue (L ω)) 0 (T i) 0 f
    let v := fun i ω => leftInterface (landscapeValue (L ω)) 0 (T i) 0 f
    let c := fun i => ((T i)^((1:ℝ)/3))⁻¹
    let Z := fun z : ℝ × ℝ => (z.1 - z.2) / ((2:ℝ)^((8:ℝ)/3)*θ)
    TendstoInMeasure Q (fun i ω => c i * (u i ω - v i ω)) l 0 ∧
    TendstoInDistribution (fun i ω => c i * u i ω) l Z (fun _ => Q) (ν.prod ν) ∧
    TendstoInDistribution (fun i ω => c i * v i ω) l Z (fun _ => Q) (ν.prod ν) := by
  intro f u v c Z
  have hz : Measurable Z := by unfold Z; fun_prop
  have hp := hs.prod hs
  let R := (flatLaw σ).prod (flatLaw σ)
  let W := Z ∘ Prod.map scaledHeight scaledHeight
  have hw : Measurable W := hz.comp hp.measurable
  have he : (⟨R.map W,(Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(ν.prod ν).map Z,(Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map hz hp.measurable).symm.trans (congrArg (Measure.map Z) hp.map_eq)
  have transfer (X : ι → Ω → ℝ) (hx : TendstoInDistribution X l W (fun _ => Q) R) :
      TendstoInDistribution X l Z (fun _ => Q) (ν.prod ν) := by
    refine ⟨hx.forall_aemeasurable,hz.aemeasurable,?_⟩
    rw [← he]
    exact hx.tendsto
  obtain ⟨ha,hb,hc⟩ := wedge_limit hσ h hl ht hT hθ
  exact ⟨ha,transfer _ hb,transfer _ hc⟩

end Shocks
end
