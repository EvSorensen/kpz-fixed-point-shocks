import Shocks.WienerTilt
import Shocks.RandomProjection

/-! Changing the drift of one axis of three-dimensional Brownian motion. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def driftRadius (a : ℝ) (w : WienerTriple) := radialWiener (slopePath a w.1,w.2)

theorem measurable_driftRadius (a : ℝ) : Measurable (driftRadius a) :=
  measurable_radialWiener.comp (((measurable_slopePath a).comp measurable_fst).prodMk measurable_snd)

theorem radial_tilt_integral {T : ℝ≥0} (ht : 0 < T) (a : ℝ)
    {H : WienerPath → ℝ≥0∞} (hm : Measurable H)
    (hH : ∀ w v : WienerPath, EqOn w v (Iic T) → H w = H v) :
    (∫⁻ w, H (driftRadius a w) ∂tripleWiener) =
      ∫⁻ w, H (radialWiener w) * driverMean (fun z => tiltWeight T a z.1)
        (radialWiener w T) ∂tripleWiener := by
  have h₁ : Measurable (fun w => H (driftRadius a w)) := hm.comp (measurable_driftRadius a)
  have h₂ : Measurable (fun w : WienerTriple => H (radialWiener w) * tiltWeight T a (w.1 T)) :=
    (hm.comp measurable_radialWiener).mul
      ((measurable_tiltWeight T a).comp ((ContinuousMap.measurable_eval _).comp measurable_fst))
  rw [← radial_uniform (measurable_tiltWeight T a) ht hm,lintegral_prod_symm _ h₁.aemeasurable,
    lintegral_prod_symm _ h₂.aemeasurable]
  apply lintegral_congr
  intro p
  have hp : Measurable (fun w => H (radialWiener (w,p))) :=
    (hm.comp measurable_radialWiener).comp measurable_prodMk_right
  apply wiener_tilt_integral ht a hp
  intro w v he
  apply hH
  intro t h
  change radial (w t) (p.1 t) (p.2 t) = radial (v t) (p.1 t) (p.2 t)
  rw [he h]

end Shocks
end
