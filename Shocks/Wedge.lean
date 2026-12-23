import Shocks.FlatLimit

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

theorem wedge_eq {θ : ℝ} (hθ : 0 < θ) :
    let p := path (linearProfile (-θ))
    let q := path (linearProfile θ)
    leftShock p q = 0 ∧ rightShock p q = 0 ∧
      (fun x => max (p x) (q x)) = fun x => 2*θ*|x| := by
  have he : zeros (path (linearProfile (-θ))) (path (linearProfile θ)) = {0} := by
    ext x
    change 2*(-θ)*x = 2*θ*x ↔ x = 0
    constructor
    · intro h
      exact (mul_eq_zero.mp (show θ*x = 0 by linarith)).resolve_left hθ.ne'
    · intro h
      rw [h,mul_zero,mul_zero]
  refine ⟨by rw [leftShock,he,csInf_singleton],by rw [rightShock,he,csSup_singleton],?_⟩
  funext x
  change max (2*(-θ)*x) (2*θ*x) = _
  rw [mul_neg,neg_mul,max_comm,← abs_eq_max_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*θ)]

theorem normalization (x y θ : ℝ) :
    -(y-x)/(4*θ) = ((2:ℝ)^((2:ℝ)/3)*x - (2:ℝ)^((2:ℝ)/3)*y) /
      ((2:ℝ)^((8:ℝ)/3)*θ) := by
  have h : (2:ℝ)^((8:ℝ)/3) = (2:ℝ)^((2:ℝ)/3)*4 := by
    rw [show (8:ℝ)/3 = 2/3 + (2:ℕ) by norm_num,Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_natCast]
    norm_num
  rw [h,mul_assoc,← mul_sub,mul_div_mul_left _ _ (by positivity),neg_sub]

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {l : Filter ι} [l.IsCountablyGenerated]

def scaledHeight (z : ℝ) := (2:ℝ)^((2:ℝ)/3)*z

/-- The deterministic wedge. The limit uses two independent heights with
the same flat law, each multiplied by 2^(2/3). -/
theorem wedge_limit (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) {T : ι → ℝ} (ht : ∀ i, 0 < T i)
    (hT : Tendsto T l atTop) {θ : ℝ} (hθ : 0 < θ) :
    let f := fun x : ℝ => 2*θ*|x|
    let u := fun i ω => rightInterface (landscapeValue (L ω)) 0 (T i) 0 f
    let v := fun i ω => leftInterface (landscapeValue (L ω)) 0 (T i) 0 f
    let c := fun i => ((T i)^((1:ℝ)/3))⁻¹
    let R := (flatLaw σ).prod (flatLaw σ)
    let Z := fun z : ℝ × ℝ => (scaledHeight z.1 - scaledHeight z.2) /
      ((2:ℝ)^((8:ℝ)/3)*θ)
    TendstoInMeasure Q (fun i ω => c i * (u i ω - v i ω)) l 0 ∧
    TendstoInDistribution (fun i ω => c i * u i ω) l Z (fun _ => Q) R ∧
    TendstoInDistribution (fun i ω => c i * v i ω) l Z (fun _ => Q) R := by
  obtain ⟨ha,hb,hc⟩ := wedge_eq hθ
  have H := flat_interface_limit hσ h hl ht hT hθ
  simp only [upperFront,lowerFront,ha,hb,hc,normalization] at H
  exact H

end Shocks
end
