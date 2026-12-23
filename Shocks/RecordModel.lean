import Shocks.BrownianReflection

/-! An explicit representation of the joint law of a Brownian endpoint
and its record using an independent uniform variable. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

def unitUniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitUniform := by
  constructor
  simp [unitUniform]

def recordModel (T : ℝ≥0) (x u : ℝ) := (x + √(x^2 - 2*T*log u))/2

theorem measurable_recordModel (T : ℝ≥0) : Measurable (Function.uncurry (recordModel T)) := by
  unfold Function.uncurry recordModel
  fun_prop

def reflectionWeight (T : ℝ≥0) (a x : ℝ) := exp (-(2*a*(a-x))/T)

variable {T : ℝ≥0} {a x u : ℝ}

theorem recordModel_ge (T : ℝ≥0) (x : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
    max 0 x ≤ recordModel T x u := by
  have hl := log_nonpos hu.1.le hu.2
  have hh : |x| ≤ √(x^2-2*T*log u) := le_sqrt_of_sq_le (by
    rw [sq_abs]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*(T:ℝ)) hl])
  unfold recordModel
  exact max_le (by linarith [neg_le_abs x]) (by linarith [le_abs_self x])

theorem recordModel_lt (ht : 0 < T) (ha : 0 ≤ a) (hx : x < a)
    (hu : u ∈ Ioc (0:ℝ) 1) :
    recordModel T x u < a ↔ reflectionWeight T a x < u := by
  have ht' : 0 < (T:ℝ) := ht
  have hn : 0 ≤ x^2 - 2*T*log u := sub_nonneg.mpr
    (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nonpos hu.1.le hu.2))
      (sq_nonneg x))
  have hh : recordModel T x u < a ↔ √(x^2-2*T*log u) < 2*a-x := by
    unfold recordModel
    constructor <;> intro h <;> linarith
  rw [hh,sqrt_lt hn (by linarith : 0 ≤ 2*a-x),reflectionWeight,← log_lt_log_iff
    (exp_pos _) hu.1,log_exp,div_lt_iff₀ ht']
  constructor <;> intro h <;> linarith

theorem uniform_recordModel (ht : 0 < T) (ha : 0 ≤ a) (hx : x < a) :
    unitUniform {u | recordModel T x u < a} =
      ENNReal.ofReal (1-reflectionWeight T a x) := by
  have hm : Measurable (recordModel T x) := (measurable_recordModel T).of_uncurry_left
  rw [unitUniform,Measure.restrict_apply (measurableSet_lt hm measurable_const)]
  have he : {u | recordModel T x u < a} ∩ Ioc 0 1 = Ioc (reflectionWeight T a x) 1 := by
    ext u
    constructor
    · rintro ⟨h,hu⟩
      exact ⟨(recordModel_lt ht ha hx hu).mp h,hu.2⟩
    · intro hu
      have hu' : u ∈ Ioc (0:ℝ) 1 := ⟨lt_trans (exp_pos _) hu.1,hu.2⟩
      exact ⟨(recordModel_lt ht ha hx hu').mpr hu.1,hu'⟩
  rw [he,Real.volume_Ioc]

theorem gaussian_reflection_weight (T : ℝ≥0) (a x : ℝ) :
    gaussianPDF (2*a) T x = gaussianPDF 0 T x * ENNReal.ofReal (reflectionWeight T a x) := by
  unfold gaussianPDF gaussianPDFReal reflectionWeight
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc _ (exp _) (exp _),← exp_add,sub_zero]
  congr 3
  ring

theorem reflected_density_sum (T : ℝ≥0) (ha : 0 ≤ a) (hx : x < a) :
    gaussianPDF 0 T x * ENNReal.ofReal (1-reflectionWeight T a x) +
      gaussianPDF (2*a) T x = gaussianPDF 0 T x := by
  have hw : reflectionWeight T a x ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hx.le))) (by positivity))
  rw [gaussian_reflection_weight,← mul_add,← ENNReal.ofReal_add (sub_nonneg.mpr hw)
    (show 0 ≤ reflectionWeight T a x from (exp_pos _).le),sub_add_cancel,ENNReal.ofReal_one,mul_one]

def recordSample (T : ℝ≥0) (p : ℝ × ℝ) := (p.1,recordModel T p.1 p.2)

theorem measurable_recordSample (T : ℝ≥0) : Measurable (recordSample T) :=
  measurable_fst.prodMk (measurable_recordModel T)

theorem recordModel_joint (ht : 0 < T) (ha : 0 ≤ a) {s : Set ℝ} (hs : MeasurableSet s) :
    ((gaussianReal 0 T).prod unitUniform).map (recordSample T) (s ×ˢ Iio a) +
      gaussianReal (2*a) T (s ∩ Iio a) = gaussianReal 0 T (s ∩ Iio a) := by
  let A := recordSample T ⁻¹' (s ×ˢ Iio a)
  have hm : MeasurableSet A := (measurable_recordSample T) (hs.prod measurableSet_Iio)
  let f := fun x => unitUniform (Prod.mk x ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_left hm
  have he (x : ℝ) : gaussianPDF 0 T x * f x =
      (s ∩ Iio a).indicator
        (fun y => gaussianPDF 0 T y * ENNReal.ofReal (1-reflectionWeight T a y)) x := by
    by_cases h : x ∈ s ∩ Iio a
    · rw [indicator_of_mem h]
      have hA : Prod.mk x ⁻¹' A = {u | recordModel T x u < a} := by
        ext u
        exact and_iff_right h.1
      rw [show f x = _ from congrArg unitUniform hA,uniform_recordModel ht ha h.2]
    · rw [indicator_of_notMem h]
      have hz : f x = 0 := by
        have hs' : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hm
        rw [show f x = _ from Measure.restrict_apply (μ := (volume : Measure ℝ))
          (s := Ioc 0 1) hs']
        suffices Prod.mk x ⁻¹' A ∩ Ioc (0:ℝ) 1 = ∅ by rw [this,measure_empty]
        apply eq_empty_of_forall_notMem
        rintro u ⟨⟨hxs,hxu⟩,hu⟩
        exact h ⟨hxs,lt_of_le_of_lt ((le_max_right _ _).trans (recordModel_ge T x hu)) hxu⟩
      rw [hz,mul_zero]
  rw [Measure.map_apply (measurable_recordSample T) (hs.prod measurableSet_Iio),Measure.prod_apply hm]
  change (∫⁻ x, f x ∂gaussianReal 0 T) + _ = _
  rw [gaussianReal_of_var_ne_zero 0 ht.ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  simp only [Pi.mul_apply,he]
  rw [lintegral_indicator (hs.inter measurableSet_Iio),gaussianReal_apply _ ht.ne']
  have h₁ : (gaussianReal 0 T) (s ∩ Iio a) = _ := gaussianReal_apply _ ht.ne' _
  rw [gaussianReal_of_var_ne_zero 0 ht.ne'] at h₁
  rw [h₁,← lintegral_add_right _ (measurable_gaussianPDF _ _)]
  exact lintegral_congr_ae ((ae_restrict_mem (hs.inter measurableSet_Iio)).mono
    fun x hx => reflected_density_sum T ha hx.2)

end Shocks
end
