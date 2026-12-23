import Shocks.PitmanStep

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks


theorem gaussian_down (T : ℝ≥0) {x y : ℝ} (h : x^2 ≤ y^2) :
    gaussianPDFReal 0 T y ≤ gaussianPDFReal 0 T x := by
  simp only [gaussianPDFReal,sub_zero]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))) (by positivity)

theorem finite_density_difference {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (hle : ∀ x ∈ Ioo a b, g x ≤ f x) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (f x) - ENNReal.ofReal (g x)) =
      ENNReal.ofReal (∫ x in a..b, f x - g x) := by
  have hi : IntegrableOn (fun x => f x - g x) (Ioo a b) volume :=
    (hf.sub hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ f x - g x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => sub_nonneg.mpr (hle x hx)
  rw [intervalIntegral.integral_of_le hab,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi hp]
  exact lintegral_congr fun x => (ENNReal.ofReal_sub _ (hn x)).symm

variable {r v R : ℝ}

/-- Integrating over the old driving coordinate gives the killed
Gaussian density integrated from the absolute terminal coordinate
to the new barrier. -/
theorem pitman_averaged_density (T : ℝ≥0) (hr : 0 ≤ r) (hv : |v| ≤ R) :
    (∫⁻ u in Ioo (-r) (cutEndpoint r R v), gaussianPDF u T v - gaussianPDF u T R) =
      ∫⁻ y in Ioo |v| R, gaussianPDF r T y - gaussianPDF (-r) T y := by
  let f := gaussianPDFReal 0 T
  have hf : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have ho (x : ℝ) : f (-x) = f x := by simp [f,gaussianPDFReal]
  have hp (a x : ℝ) : gaussianPDF a T x = ENNReal.ofReal (f (x-a)) := by
    simp [gaussianPDF,f,gaussianPDFReal]
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨hh,hk⟩ := pitman_cut hr hv₁
  simp only [hp,sub_neg_eq_add]
  have hl (u : ℝ) (hu : u ∈ Ioo (-r) (cutEndpoint r R v)) : f (R-u) ≤ f (v-u) := by
    have h : 0 ≤ (R-v)*(R+v-2*u) := mul_nonneg (by linarith) (by linarith [hu.2])
    exact gaussian_down T (by nlinarith)
  have hm (y : ℝ) (hy : y ∈ Ioo |v| R) : f (y+r) ≤ f (y-r) := by
    have h : 0 ≤ y := (abs_nonneg _).trans hy.1.le
    exact gaussian_down T (by nlinarith [mul_nonneg h hr])
  rw [finite_density_difference (f := fun x => f (v-x)) (g := fun x => f (R-x)) hh (hf.comp (continuous_const.sub continuous_id))
      (hf.comp (continuous_const.sub continuous_id)) (fun _ => gaussianPDFReal_nonneg _ _ _) hl,
    finite_density_difference (f := fun x => f (x-r)) (g := fun x => f (x+r)) hv (hf.comp (continuous_id.sub continuous_const))
      (hf.comp (continuous_id.add continuous_const)) (fun _ => gaussianPDFReal_nonneg _ _ _) hm]
  exact congrArg ENNReal.ofReal (pitman_reflection_integral hf ho r R v)

end Shocks
end
