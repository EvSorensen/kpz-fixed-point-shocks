import Shocks.PitmanStrip

open MeasureTheory ProbabilityTheory StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {k : ℝ → ℝ≥0∞} {F : ℝ × ℝ → ℝ≥0∞}

def driverMean (F : ℝ × ℝ → ℝ≥0∞) (r : ℝ) :=
  (ENNReal.ofReal (2*r))⁻¹ * ∫⁻ x in Ioo (-r) r, F (x,r)

theorem measurable_driverMean (hf : Measurable F) : Measurable (driverMean F) := by
  classical
  let A := {z : ℝ × ℝ | |z.1| < z.2}
  have ha : MeasurableSet A := measurableSet_lt (show Measurable (fun p : ℝ × ℝ => |p.1|) from continuous_fst.abs.measurable) measurable_snd
  have he (r : ℝ) : (∫⁻ x in Ioo (-r) r, F (x,r)) = ∫⁻ x, A.indicator F (x,r) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro x
    by_cases h : |x| < r
    · rw [indicator_of_mem (show x ∈ Ioo (-r) r from abs_lt.mp h),
        indicator_of_mem (show (x,r) ∈ A from h)]
    · rw [indicator_of_notMem (show x ∉ Ioo (-r) r from mt abs_lt.mpr h),
        indicator_of_notMem (show (x,r) ∉ A from h)]
  unfold driverMean
  simp_rw [he]
  exact (by fun_prop : Measurable (fun r : ℝ => (ENNReal.ofReal (2*r))⁻¹)).mul
    (hf.indicator ha).lintegral_prod_left'

theorem stripLaw_integral (hk : Measurable k) (hf : Measurable F) :
    (∫⁻ z, F z ∂stripLaw k) = ∫⁻ y, k y * ∫⁻ x in Ioo (-y) y, F (x,y) := by
  classical
  let A := {z : ℝ × ℝ | |z.1| < z.2}
  have ha : MeasurableSet A := measurableSet_lt (show Measurable (fun p : ℝ × ℝ => |p.1|) from continuous_fst.abs.measurable) measurable_snd
  have hm : Measurable (fun z : ℝ × ℝ => k z.2) := hk.comp measurable_snd
  rw [stripLaw,lintegral_withDensity_eq_lintegral_mul _ hm hf,← lintegral_indicator ha,
    lintegral_prod_symm _ ((hm.mul hf).indicator ha).aemeasurable]
  apply lintegral_congr
  intro y
  rw [← lintegral_const_mul _ (show Measurable (fun x => F (x,y)) from hf.comp measurable_prodMk_right),
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases h : |x| < y
  · rw [indicator_of_mem (show x ∈ Ioo (-y) y from abs_lt.mp h),
      indicator_of_mem (show (x,y) ∈ A from h)]
    rfl
  · rw [indicator_of_notMem (show x ∉ Ioo (-y) y from mt abs_lt.mpr h),
      indicator_of_notMem (show (x,y) ∉ A from h)]

theorem driverMean_integral (F : ℝ × ℝ → ℝ≥0∞) (y : ℝ) :
    (∫⁻ _ in Ioo (-y) y, driverMean F y) = ∫⁻ x in Ioo (-y) y, F (x,y) := by
  rcases le_or_gt y 0 with h|h
  · simp [Ioo_eq_empty (show ¬ -y < y by linarith)]
  rw [setLIntegral_const,Real.volume_Ioo,show y - -y = 2*y by ring,driverMean,
    mul_comm,ENNReal.mul_inv_cancel_left (by positivity) ENNReal.ofReal_ne_top]

theorem stripLaw_uniform (hk : Measurable k) (hf : Measurable F) :
    (∫⁻ z, F z ∂stripLaw k) = ∫⁻ z, driverMean F z.2 ∂stripLaw k := by
  rw [stripLaw_integral hk hf,stripLaw_integral hk
    (show Measurable (fun z : ℝ × ℝ => driverMean F z.2) from
      (measurable_driverMean hf).comp measurable_snd)]
  simp_rw [driverMean_integral]

end Shocks
end
