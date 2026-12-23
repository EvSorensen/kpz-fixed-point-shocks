import Shocks.PlanarGaussian

/-! Joint law of the first coordinate and the Euclidean norm of
three independent centered Gaussian coordinates of variance T. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0} {F : ℝ × ℝ → ℝ≥0∞}

abbrev TripleReal := ℝ × ℝ × ℝ

def tripleGaussian (T : ℝ≥0) :=
  (gaussianReal 0 T).prod ((gaussianReal 0 T).prod (gaussianReal 0 T))

instance (T : ℝ≥0) : IsProbabilityMeasure (tripleGaussian T) := by
  unfold tripleGaussian
  infer_instance

def axisRadius (p : TripleReal) := (p.1,radial p.1 p.2.1 p.2.2)

theorem measurable_axisRadius : Measurable axisRadius := by
  unfold axisRadius radial
  fun_prop

theorem radial_density (T : ℝ≥0) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    gaussianPDF 0 T x * ENNReal.ofReal (r/T * exp (-(r^2)/(2*T))) =
    ENNReal.ofReal (r / √(x^2+r^2)) * entranceDensity T (√(x^2+r^2)) := by
  have hp : 0 < √(x^2+r^2) := by positivity
  unfold entranceDensity gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),sub_zero,
    sub_zero,sq_sqrt (by positivity),mul_mul_mul_comm _ (exp _) _ (exp _),← exp_add,
    ← add_div,← neg_add]
  congr 1
  field_simp

theorem transverse_integral (ht : 0 < T) (hf : Measurable F) (x : ℝ) :
    gaussianPDF 0 T x * (∫⁻ p : ℝ × ℝ, F (x,radial x p.1 p.2)
      ∂(gaussianReal 0 T).prod (gaussianReal 0 T)) =
      ∫⁻ y in Ioi |x|, entranceDensity T y * F (x,y) := by
  let f := fun u : ℝ => F (x,√(x^2+u))
  have hm : Measurable f := by unfold f; fun_prop
  simp only [radial,add_assoc]
  rw [planar_integral ht hm,radius_change,← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [← mul_assoc,radial_density T x hr,mul_assoc]

theorem stripLaw_vertical {k : ℝ → ℝ≥0∞} (hk : Measurable k) (hf : Measurable F) :
    (∫⁻ z, F z ∂stripLaw k) = ∫⁻ x, ∫⁻ y in Ioi |x|, k y * F (x,y) := by
  let A := {z : ℝ × ℝ | |z.1| < z.2}
  have ha : MeasurableSet A := measurableSet_lt continuous_fst.abs.measurable measurable_snd
  have hm : Measurable (fun z : ℝ × ℝ => k z.2) := hk.comp measurable_snd
  rw [stripLaw,lintegral_withDensity_eq_lintegral_mul _ hm hf,← lintegral_indicator ha,
    lintegral_prod _ ((hm.mul hf).indicator ha).aemeasurable]
  apply lintegral_congr
  intro x
  rw [← lintegral_indicator measurableSet_Ioi]
  rfl

theorem axisRadius_integral (ht : 0 < T) (hf : Measurable F) :
    (∫⁻ p, F (axisRadius p) ∂tripleGaussian T) = ∫⁻ z, F z ∂stripLaw (entranceDensity T) := by
  have hm : Measurable (fun p : TripleReal => F (axisRadius p)) := hf.comp measurable_axisRadius
  rw [tripleGaussian,lintegral_prod _ hm.aemeasurable,
    gaussianReal_of_var_ne_zero 0 ht.ne']
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
    hm.lintegral_prod_right',stripLaw_vertical (measurable_entranceDensity T) hf]
  apply lintegral_congr
  intro x
  rw [← gaussianReal_of_var_ne_zero 0 ht.ne']
  exact transverse_integral ht hf x

theorem axisRadius_law (ht : 0 < T) :
    HasLaw axisRadius (stripLaw (entranceDensity T)) (tripleGaussian T) := by
  refine ⟨measurable_axisRadius.aemeasurable,?_⟩
  ext s hs
  have hf : Measurable (s.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hs
  have he := axisRadius_integral ht hf
  rw [← lintegral_map hf measurable_axisRadius,lintegral_indicator hs,lintegral_indicator hs] at he
  simpa using he

theorem axisRadius_pitman (ht : 0 < T) :
    IdentDistrib axisRadius (fun w : WienerPath => (w T,pitmanPath w T))
      (tripleGaussian T) wiener :=
  ⟨measurable_axisRadius.aemeasurable,(pitman_entrance_law ht).aemeasurable,
    (axisRadius_law ht).map_eq.trans (pitman_entrance_law ht).map_eq.symm⟩

end Shocks
end
