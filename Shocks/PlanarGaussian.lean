import Shocks.PitmanUniform
import Shocks.Radial
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Polar change of variables in the two transverse Gaussian coordinates. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0}

theorem polar_square_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p : ℝ × ℝ, f (p.1^2+p.2^2)) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * f (r^2) * ENNReal.ofReal (2*π) := by
  have he (p : ℝ × ℝ) : (polarCoord.symm p).1^2+(polarCoord.symm p).2^2 = p.1^2 := by
    change (p.1 * cos p.2)^2 + (p.1 * sin p.2)^2 = _
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  rw [← lintegral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  simp only [he,smul_eq_mul]
  rw [lintegral_prod _ (by fun_prop)]
  simp only [setLIntegral_const,Real.volume_Ioo,show π - -π = 2*π by ring]

theorem gaussian_pair_density (T : ℝ≥0) (x y : ℝ) :
    gaussianPDF 0 T x * gaussianPDF 0 T y =
    ENNReal.ofReal ((2*π*T)⁻¹ * exp (-(x^2+y^2)/(2*T))) := by
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity),mul_mul_mul_comm,← exp_add,← pow_two,
    inv_pow,sq_sqrt (by positivity),sub_zero,sub_zero,← add_div,← neg_add]

theorem planar_integral (ht : 0 < T) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p : ℝ × ℝ, f (p.1^2+p.2^2) ∂(gaussianReal 0 T).prod (gaussianReal 0 T)) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r/T * exp (-(r^2)/(2*T))) * f (r^2) := by
  have ht' : 0 < (T:ℝ) := ht
  let g := fun u : ℝ => ENNReal.ofReal ((2*π*T)⁻¹ * exp (-u/(2*T))) * f u
  have hg : Measurable g := by unfold g; fun_prop
  have hm := measurable_gaussianPDF 0 T
  rw [gaussianReal_of_var_ne_zero 0 ht.ne',prod_withDensity hm hm,
    ← Measure.volume_eq_prod,lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z : ℝ × ℝ => gaussianPDF 0 T z.1 * gaussianPDF 0 T z.2) from
        (hm.comp measurable_fst).mul (hm.comp measurable_snd)) (by fun_prop)]
  simp only [Pi.mul_apply,gaussian_pair_density]
  change (∫⁻ p : ℝ × ℝ, g (p.1^2+p.2^2)) = _
  rw [polar_square_integral hg]
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono ?_)
  intro r hr
  have hr' : 0 < r := hr
  simp only [g]
  rw [mul_comm _ (ENNReal.ofReal (2*π)),← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem radius_change (x : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioi |x|, g y) = ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r / √(x^2+r^2)) * g (√(x^2+r^2)) := by
  let f := fun r : ℝ => √(x^2+r^2)
  have h (r : ℝ) (hr : 0 < r) : |x| < f r := by
    unfold f
    rw [lt_sqrt (abs_nonneg _),sq_abs]
    linarith [sq_pos_of_pos hr]
  have he : f '' Ioi 0 = Ioi |x| := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact h r hr
    · intro hy
      have hy' : |x| < y := hy
      have hy₀ := lt_of_le_of_lt (abs_nonneg x) hy'
      have hp : 0 < y^2-x^2 := by
        rw [← sq_abs x]
        exact sub_pos.mpr (pow_lt_pow_left₀ hy' (abs_nonneg x) (by decide))
      refine ⟨√(y^2-x^2),sqrt_pos.2 hp,?_⟩
      simp [f,sq_sqrt hp.le,sqrt_sq hy₀.le]
  have hd (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (r / f r) (Ioi 0) r := by
    have hr' : 0 < r := hr
    have hh := (((hasDerivAt_id' r).pow 2).const_add (x^2)).sqrt (by simp only [Pi.pow_apply]; positivity)
    convert hh.hasDerivWithinAt using 1
    simp only [f,Pi.pow_apply]
    ring
  have hi : InjOn f (Ioi 0) := by
    intro u hu v hv huv
    have he' : x^2+u^2 = x^2+v^2 := (sqrt_inj (by positivity) (by positivity)).mp huv
    nlinarith [show 0 < u from hu,show 0 < v from hv]
  rw [← he,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi g]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [abs_of_nonneg (show 0 ≤ r / f r by unfold f; positivity)]

end Shocks
end
