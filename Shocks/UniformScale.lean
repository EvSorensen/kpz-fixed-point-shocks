import Shocks.PitmanUniform

/-! Scaling the conditional uniform law on an interval. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

theorem uniform_rescale {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    driverMean (fun z => f (r*z.1 / z.2)) s = driverMean (fun z => f z.1) r := by
  let a := r/s
  have ha : 0 < a := by unfold a; positivity
  have he : (fun x => a*x) '' Ioo (-s) s = Ioo (-r) r := by
    have he' : a*s = r := div_mul_cancel₀ _ hs.ne'
    rw [image_mul_left_Ioo ha,mul_neg,he']
  have hd (x : ℝ) (_ : x ∈ Ioo (-s) s) :
      HasDerivWithinAt (fun y => a*y) a (Ioo (-s) s) x := by
    simpa using ((hasDerivAt_id' x).const_mul a).hasDerivWithinAt (s := Ioo (-s) s)
  have hi : InjOn (fun x => a*x) (Ioo (-s) s) :=
    fun _ _ _ _ h => mul_left_cancel₀ ha.ne' h
  have hm : Measurable (fun x => f (a*x)) := by fun_prop
  have hu := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi f
  rw [he,abs_of_pos ha,lintegral_const_mul _ hm] at hu
  have hc : (ENNReal.ofReal (2*r))⁻¹ * ENNReal.ofReal a = (ENNReal.ofReal (2*s))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    unfold a
    congr 1
    field_simp
  have hx (x : ℝ) : r*x/s = a*x := by unfold a; ring
  simp only [driverMean,hx,hu,← mul_assoc,hc]

theorem stripLaw_positive (k : ℝ → ℝ≥0∞) : ∀ᵐ z ∂stripLaw k, 0 < z.2 := by
  let A := {z : ℝ × ℝ | |z.1| < z.2}
  have ha : MeasurableSet A := measurableSet_lt continuous_fst.abs.measurable measurable_snd
  have hp : ∀ᵐ z ∂stripLaw k, z ∈ A :=
    withDensity_absolutelyContinuous (volume.restrict A) (fun z => k z.2)
      (show volume.restrict A Aᶜ = 0 from ae_restrict_mem ha)
  exact hp.mono fun z hz => (abs_nonneg _).trans_lt hz

theorem direction_integral {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (r*z.1/z.2) ∂stripLaw (entranceDensity 1)) =
      driverMean (fun z => f z.1) r := by
  have hm : Measurable (fun z : ℝ × ℝ => f (r*z.1/z.2)) := by fun_prop
  have hp : IsProbabilityMeasure (stripLaw (entranceDensity 1)) := by
    rw [← (pitman_entrance_law zero_lt_one).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (pitman_entrance_law zero_lt_one).aemeasurable).mpr inferInstance
  rw [stripLaw_uniform (measurable_entranceDensity 1) hm]
  have he := lintegral_congr_ae (μ := stripLaw (entranceDensity 1))
    (f := fun z => driverMean (fun p => f (r*p.1/p.2)) z.2)
    (g := fun _ => driverMean (fun z => f z.1) r)
    ((stripLaw_positive _).mono fun z hz => uniform_rescale hr hz hf)
  simpa using he

end Shocks
end
