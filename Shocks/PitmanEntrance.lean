import Shocks.PitmanMixture
import Shocks.PitmanPath

/-! The entrance law at zero. No division by the current radius
is needed because the Brownian driver starts at zero. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

theorem centeredPDF_slope (T : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 T) (-(x / T) * gaussianPDFReal 0 T x) x := by
  simp only [gaussianPDFReal,sub_zero]
  convert ((((hasDerivAt_id' x).pow 2).neg.div_const (2*(T:ℝ))).exp.const_mul
    (√(2*π*(T:ℝ)))⁻¹) using 1
  · funext y
    simp only [Pi.neg_apply,Pi.pow_apply,gaussianPDFReal,sub_zero]
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

def entranceDensity (T : ℝ≥0) (y : ℝ) :=
  ENNReal.ofReal (y / T * gaussianPDFReal 0 T y)

theorem entrance_integral (T : ℝ≥0) {v R : ℝ} (h : |v| ≤ R) :
    (∫⁻ y in Ioo |v| R, entranceDensity T y) = gaussianPDF 0 T v - gaussianPDF 0 T R := by
  let f := fun y : ℝ => y / T * gaussianPDFReal 0 T y
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have hd (y : ℝ) : HasDerivAt (fun z => -gaussianPDFReal 0 T z) (f y) y := by
    simpa only [f,neg_mul,neg_neg] using! (centeredPDF_slope T y).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := |v|) (b := R)
    (fun y _ => hd y) (hc.intervalIntegrable _ _)
  have hi : IntegrableOn f (Ioo |v| R) volume := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ y ∂volume.restrict (Ioo |v| R), 0 ≤ f y :=
    (ae_restrict_mem measurableSet_Ioo).mono fun y hy =>
      mul_nonneg (div_nonneg ((abs_nonneg _).trans hy.1.le) (by positivity)) (gaussianPDFReal_nonneg _ _ _)
  rw [intervalIntegral.integral_of_le h,← setIntegral_congr_set Ioo_ae_eq_Ioc] at he
  change (∫⁻ y in Ioo |v| R, ENNReal.ofReal (f y)) = _
  have hv : gaussianPDFReal 0 T |v| = gaussianPDFReal 0 T v := by
    simp only [gaussianPDFReal,sub_zero,sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,he,hv,neg_sub_neg,
    ENNReal.ofReal_sub _ (gaussianPDFReal_nonneg _ _ _)]
  rfl

theorem pitman_entrance {T : ℝ≥0} (ht : 0 < T) {s : Set ℝ} (hs : MeasurableSet s)
    (R : ℝ) :
    wiener {w : WienerPath | w T ∈ s ∧ pitmanPath w T < R} =
      ∫⁻ v in s ∩ Ioo (-R) R, ∫⁻ y in Ioo |v| R, entranceDensity T y := by
  have he := pitman_step_law ht (le_refl (0:ℝ)) hs R
  have hw : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  refine Eq.trans (measure_congr ?_) (he.trans ?_)
  · filter_upwards [hw] with w h
    have hh : 0 ≤ recordValue w T := h.symm.trans_le (le_recordValue _ zero_le)
    simp [pitmanPath,nextPitman,max_eq_right hh]
  · simp only [stepRegion,zero_add,zero_sub]
    apply setLIntegral_congr_fun (hs.inter measurableSet_Ioo)
    intro v hv
    exact (entrance_integral T (abs_le.mpr ⟨hv.2.1.le,hv.2.2.le⟩)).symm

end Shocks
end
