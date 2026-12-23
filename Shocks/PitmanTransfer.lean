import Shocks.PitmanUniform
import StationaryHorizon.WienerRestart

/-! Propagation of tests of the terminal driver and height. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {F : ℝ × ℝ → ℝ≥0∞} {T : ℝ≥0}

def pitmanNext (T : ℝ≥0) (F : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  ∫⁻ w, F (pitmanStep p.2 T (p.1,w)) ∂wiener

theorem measurable_pitmanNext (T : ℝ≥0) (hf : Measurable F) :
    Measurable (pitmanNext T F) := by
  let g := fun p : (ℝ × ℝ) × WienerPath => pitmanStep p.1.2 T (p.1.1,p.2)
  have hm : Measurable (fun p : (ℝ × ℝ) × WienerPath => recordValue p.2 T) :=
    recordValue_continuous.measurable.comp (measurable_snd.prodMk measurable_const)
  have hg : Measurable g := by
    unfold g pitmanStep nextPitman
    fun_prop
  exact (hf.comp hg).lintegral_prod_right'

theorem measurable_killedDensity (T : ℝ≥0) (r : ℝ) : Measurable (killedDensity T r) :=
  (measurable_gaussianPDF _ _).sub (measurable_gaussianPDF _ _)

theorem pitmanNext_mean (ht : 0 < T) (hf : Measurable F) {r : ℝ} (hr : 0 ≤ r) :
    driverMean (pitmanNext T F) r =
      (ENNReal.ofReal (2*r))⁻¹ * ∫⁻ z, F z ∂stripLaw (killedDensity T r) := by
  rw [← pitman_transition_law ht hr,lintegral_map hf (measurable_pitmanStep r T),
    lintegral_prod (fun p => F (pitmanStep r T p)) (hf.comp (measurable_pitmanStep r T)).aemeasurable]
  rfl

theorem pitmanNext_uniform (ht : 0 < T) (hf : Measurable F) {r : ℝ} (hr : 0 ≤ r) :
    driverMean (pitmanNext T F) r =
      driverMean (pitmanNext T (fun z => driverMean F z.2)) r := by
  rw [pitmanNext_mean ht hf hr,pitmanNext_mean ht
    (show Measurable (fun z : ℝ × ℝ => driverMean F z.2) from
      (measurable_driverMean hf).comp measurable_snd) hr,
    stripLaw_uniform (measurable_killedDensity T r) hf]

theorem driverMean_weight (hf : Measurable F) (g : ℝ → ℝ≥0∞) (r : ℝ) :
    driverMean (fun p => g p.2 * F p) r = g r * driverMean F r := by
  unfold driverMean
  simp only
  rw [lintegral_const_mul _ (show Measurable (fun x => F (x,r)) from hf.comp measurable_prodMk_right),mul_left_comm]

theorem pitman_nonneg (s : ℝ≥0) : ∀ᵐ w ∂wiener, 0 ≤ pitmanPath w s := by
  have hw : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  filter_upwards [hw] with w h
  change 0 ≤ 2 * recordValue w s - w s
  linarith [le_recordValue w (show 0 ≤ s from zero_le),le_recordValue w (le_refl s)]

theorem pitman_start_uniform (ht : 0 < T) (hf : Measurable F) :
    (∫⁻ w, F (w T,pitmanPath w T) ∂wiener) =
      ∫⁻ w, driverMean F (pitmanPath w T) ∂wiener := by
  have hm : Measurable (fun z : ℝ × ℝ => driverMean F z.2) :=
    (measurable_driverMean hf).comp measurable_snd
  exact ((pitman_entrance_law ht).lintegral_comp hf.aemeasurable).trans
    ((stripLaw_uniform (measurable_entranceDensity T) hf).trans
      ((pitman_entrance_law ht).lintegral_comp hm.aemeasurable).symm)

end Shocks
end
