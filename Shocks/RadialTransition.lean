import Shocks.AxisTilt

/-! Equality of the transition integrals for the three-dimensional
radius and the Pitman transform started with uniform driver. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0} {r : ℝ} {f : ℝ → ℝ≥0∞}

def radialNext (T : ℝ≥0) (f : ℝ → ℝ≥0∞) (r : ℝ) :=
  ∫⁻ p, f (radial (r+p.1) p.2.1 p.2.2) ∂tripleGaussian T

theorem measurable_radialNext (T : ℝ≥0) (hf : Measurable f) :
    Measurable (radialNext T f) := by
  have hm : Measurable (fun z : ℝ × TripleReal =>
      f (radial (z.1+z.2.1) z.2.2.1 z.2.2.2)) := by unfold radial; fun_prop
  exact hm.lintegral_prod_right'

theorem radialNext_tilt (ht : 0 < T) (hf : Measurable f) (r : ℝ) :
    radialNext T f r =
      ∫⁻ z, ENNReal.ofReal (axisTilt T r z.1) * f z.2 ∂stripLaw (entranceDensity T) := by
  have hp : MeasurePreserving (fun x => r+x) (gaussianReal 0 T) (gaussianReal r T) :=
    ⟨by fun_prop,by rw [gaussianReal_map_const_add,zero_add]⟩
  have hp' := hp.prod (MeasurePreserving.id ((gaussianReal 0 T).prod (gaussianReal 0 T)))
  have hm : Measurable (fun p => f (axisRadius p).2) :=
    hf.comp measurable_axisRadius.snd
  have hw : Measurable (fun p : TripleReal => ENNReal.ofReal (axisTilt T r p.1)) :=
    (measurable_axisTilt _ _).comp measurable_fst
  have hv : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (axisTilt T r z.1) * f z.2) :=
    ((measurable_axisTilt _ _).comp measurable_fst).mul (hf.comp measurable_snd)
  refine (hp'.lintegral_comp hm).trans ?_
  rw [gaussian_axis_shift ht r,prod_withDensity_left (measurable_axisTilt _ _),
    lintegral_withDensity_eq_lintegral_mul _ hw hm]
  exact axisRadius_integral ht hv

theorem radialNext_pitman (ht : 0 < T) (hr : 0 < r) (hf : Measurable f) :
    radialNext T f r = driverMean (pitmanNext T (fun p => f p.2)) r := by
  have hm : Measurable (fun p : ℝ × ℝ => f p.2) := hf.comp measurable_snd
  have hv : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (axisTilt T r z.1) * f z.2) :=
    ((measurable_axisTilt _ _).comp measurable_fst).mul hm
  rw [radialNext_tilt ht hf,pitmanNext_mean ht hm hr.le,
    stripLaw_integral (measurable_entranceDensity T) hv,
    stripLaw_integral (measurable_killedDensity T r) hm,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
  apply lintegral_congr
  intro y
  simp only
  rw [lintegral_mul_const _ (measurable_axisTilt T r),setLIntegral_const,Real.volume_Ioo,
    show y - -y = 2*y by ring,← mul_assoc,axisTilt_density ht hr]
  ac_rfl

end Shocks
end
