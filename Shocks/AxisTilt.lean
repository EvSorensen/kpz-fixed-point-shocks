import Shocks.AxisRadius
import Shocks.PitmanTransfer

/-! Translating the three-dimensional Gaussian along its first axis.
Averaging the likelihood ratio over the terminal driver produces
the difference of two one-dimensional heat kernels. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0} {r : ℝ}

def axisTilt (T : ℝ≥0) (r x : ℝ) := exp ((r*x-r^2/2)/T)

theorem measurable_axisTilt (T : ℝ≥0) (r : ℝ) :
    Measurable (fun x => ENNReal.ofReal (axisTilt T r x)) := by
  unfold axisTilt
  fun_prop

theorem shifted_pdf (T : ℝ≥0) (r x : ℝ) :
    gaussianPDFReal r T x = gaussianPDFReal 0 T x * axisTilt T r x := by
  unfold axisTilt gaussianPDFReal
  rw [mul_assoc _ (exp _) (exp _),← exp_add,sub_zero]
  congr 2
  ring

theorem gaussian_axis_shift (ht : 0 < T) (r : ℝ) :
    gaussianReal r T = (gaussianReal 0 T).withDensity
      (fun x => ENNReal.ofReal (axisTilt T r x)) := by
  rw [gaussianReal_of_var_ne_zero _ ht.ne',gaussianReal_of_var_ne_zero _ ht.ne',
    ← withDensity_mul _ (measurable_gaussianPDF 0 T) (measurable_axisTilt T r)]
  congr 1
  funext x
  rw [Pi.mul_apply,gaussianPDF,shifted_pdf,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

theorem axisTilt_integral (ht : 0 < T) (hr : 0 < r) {y : ℝ} (hy : 0 < y) :
    (∫⁻ x in Ioo (-y) y, ENNReal.ofReal (axisTilt T r x)) =
      ENNReal.ofReal (T/r * (axisTilt T r y - axisTilt T r (-y))) := by
  have ht' : 0 < (T:ℝ) := ht
  have hc : Continuous (axisTilt T r) := by unfold axisTilt; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun z => T/r * axisTilt T r z) (axisTilt T r x) x := by
    unfold axisTilt
    convert (((((hasDerivAt_id' x).const_mul r).sub_const (r^2/2)).div_const (T:ℝ)).exp.const_mul
      ((T:ℝ)/r)) using 1
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -y) (b := y)
    (fun z _ => hd z) (hc.intervalIntegrable _ _)
  have hi : IntegrableOn (axisTilt T r) (Ioo (-y) y) volume :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ x ∂volume.restrict (Ioo (-y) y), 0 ≤ axisTilt T r x :=
    ae_of_all _ fun x => (exp_pos _).le
  rw [intervalIntegral.integral_of_le (by linarith),← setIntegral_congr_set Ioo_ae_eq_Ioc] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,he,mul_sub]

theorem axisTilt_density (ht : 0 < T) (hr : 0 < r) (y : ℝ) :
    entranceDensity T y * (∫⁻ x in Ioo (-y) y, ENNReal.ofReal (axisTilt T r x)) =
      (ENNReal.ofReal (2*r))⁻¹ * (killedDensity T r y * ENNReal.ofReal (2*y)) := by
  rcases le_or_gt y 0 with hy|hy
  · simp [Ioo_eq_empty (show ¬ -y < y by linarith),
      ENNReal.ofReal_of_nonpos (show 2*y ≤ 0 by linarith)]
  have ht' : 0 < (T:ℝ) := ht
  have hp := gaussianPDFReal_nonneg 0 T y
  have he : axisTilt T (-r) y = axisTilt T r (-y) := by simp [axisTilt]
  rw [axisTilt_integral ht hr hy,entranceDensity,killedDensity,gaussianPDF,gaussianPDF,
    ← ENNReal.ofReal_sub _ (gaussianPDFReal_nonneg _ _ _),shifted_pdf T r,shifted_pdf T (-r),he,
    ← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
    mul_comm _ (ENNReal.ofReal (2*y)),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end Shocks
end
