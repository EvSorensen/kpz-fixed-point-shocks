import Shocks.RealMixing
import Shocks.JointLimit
import Shocks.LinearFluctuations

/-! The height and interface limits with the unit flat law. Identification
of the unit flat law with the scaled GOE distribution is separate. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

def flatLaw (σ : ProbabilityMeasure Sheet) :=
  σ.toMeasure.map fun T => path (flat T) 0

instance flatLaw_probability (σ : ProbabilityMeasure Sheet) :
    IsProbabilityMeasure (flatLaw σ) := by
  have hm : Measurable (fun T => path (flat T) 0) :=
    ((continuous_eval_const 0).comp continuous_path).measurable.comp measurable_flat
  constructor
  rw [flatLaw,Measure.map_apply hm MeasurableSet.univ]
  simp

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {l : Filter ι} [l.IsCountablyGenerated]

/-- The joint law of the parabolic maxima at two distant centers tends to
the product of their common marginal. -/
theorem independent_peaks (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    {u : ι → ℝ} (hu : Tendsto u l atTop) :
    TendstoInDistribution (fun i f => twoPoints (peak 0 f) (peak (u i) f)) l
      (fun z : ℝ × ℝ => twoPoints z.1 z.2) (fun _ => sectionLaw σ)
      ((flatLaw σ).prod (flatLaw σ)) := by
  refine joint_limit (fun _ => peak_law hσ h 0) (fun i => peak_law hσ h (u i))
    (fun _ => measurable_twoPoints (measurable_peak _) (measurable_peak _)) ?_
  intro x y
  let A (b : ℝ) := (peak 0) ⁻¹' Iic b
  have hm (b : ℝ) : MeasurableSet (A b) := measurable_peak 0 measurableSet_Iic
  have ha (b : ℝ) : (flatLaw σ).real (Iic b) = (sectionLaw σ).real (A b) := by
    rw [measureReal_def,flatLaw,← (peak_law hσ h 0).map_eq,
      Measure.map_apply (measurable_peak 0) measurableSet_Iic]
    rfl
  rw [ha,ha]
  apply ((section_mixing hσ (hm x) (hm y)).comp hu).congr
  intro i
  have he (f : C(ℝ,ℝ)) : peak 0 (translatePath (u i) f) = peak (u i) f := by
    simp [peak,translatePath]
  change (sectionLaw σ).real (A x ∩ translatePath (u i) ⁻¹' A y) = _
  congr 1
  ext f
  change peak 0 f ≤ x ∧ peak 0 (translatePath (u i) f) ≤ y ↔ _
  rw [he]
  rfl

theorem linear_height_limit (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q)
    {T : ι → ℝ} (ht : ∀ i, 0 < T i) (hT : Tendsto T l atTop) {θ : ℝ} (hθ : 0 < θ) :
    TendstoInDistribution (fun i ω => ((T i)^((1:ℝ)/3))⁻¹ *
      difference (landscapeValue (L ω)) (linearProfile (-θ)) (linearProfile θ) (T i) 0)
      l (fun z : ℝ × ℝ => z.2-z.1) (fun _ => Q) ((flatLaw σ).prod (flatLaw σ)) := by
  let u (i : ι) := θ*(T i)^((1:ℝ)/3)
  have hu : Tendsto (fun i => 2*u i) l atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hT).const_mul_atTop hθ).const_mul_atTop
      (by norm_num)
  let Y := fun i f => peak (2*u i) f - peak 0 f
  have hv : TendstoInDistribution Y l (fun z : ℝ × ℝ => z.2-z.1)
      (fun _ => sectionLaw σ) ((flatLaw σ).prod (flatLaw σ)) :=
    (independent_peaks hσ h hu).continuous_comp (g := fun x : Fin 2 → ℝ => x 1 - x 0)
      (by fun_prop)
  refine ⟨fun i => (linear_gap_law hσ h hl θ (ht i)).aemeasurable,(measurable_snd.sub measurable_fst).aemeasurable,?_⟩
  apply hv.tendsto.congr
  intro i
  apply Subtype.ext
  exact (peakGap_law hσ (u i)).symm.trans (linear_gap_law hσ h hl θ (ht i)).map_eq.symm

/-- Deterministic linear initial data, with both endpoints expressed in
terms of independent unit-time flat heights. -/
theorem flat_interface_limit (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q)
    {T : ι → ℝ} (ht : ∀ i, 0 < T i) (hT : Tendsto T l atTop) {θ : ℝ} (hθ : 0 < θ) :
    let u := fun i ω => upperFront (landscapeValue (L ω)) (linearProfile (-θ))
      (linearProfile θ) (T i)
    let v := fun i ω => lowerFront (landscapeValue (L ω)) (linearProfile (-θ))
      (linearProfile θ) (T i)
    let c := fun i => ((T i)^((1:ℝ)/3))⁻¹
    let R := (flatLaw σ).prod (flatLaw σ)
    TendstoInMeasure Q (fun i ω => c i * (u i ω - v i ω)) l 0 ∧
    TendstoInDistribution (fun i ω => c i * u i ω) l
      (fun z : ℝ × ℝ => -(z.2-z.1)/(4*θ)) (fun _ => Q) R ∧
    TendstoInDistribution (fun i ω => c i * v i ω) l
      (fun z : ℝ × ℝ => -(z.2-z.1)/(4*θ)) (fun _ => Q) R :=
  linear_interface_limit ⟨σ,hσ,h⟩ hl ht hT hθ (linear_height_limit hσ h hl ht hT hθ)

end Shocks
end
