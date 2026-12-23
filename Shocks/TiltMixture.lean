import Shocks.MarkedWings
import Shocks.Fraction

/-! Decomposition into the unmarked and marked parts of the tilted law. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def stoppedMark (a : ℝ) (T : ℝ≥0) := stopAt T ∘ markedPath a

theorem measurable_stoppedMark (a : ℝ) (T : ℝ≥0) : Measurable (stoppedMark a T) :=
  (stopAt_measurable T).comp (measurable_markedPath a)

theorem mark_integral (ha : 0 < a) (ht : 0 < T) {A : Set WienerPath} (hA : MeasurableSet A) :
    ENNReal.ofReal (meanMax a T) * (markedRecords a T).map (stoppedMark a T) A =
      ∫⁻ w, ∫⁻ k in Ioo 0 (recordValue (slopePath a w) T),
        A.indicator (fun _ => (1:ℝ≥0∞)) (stopAt T (foldRecord k (slopePath a w))) ∂volume ∂wiener := by
  have hm := measurable_stoppedMark a T
  rw [Measure.map_apply hm hA,markedRecords_apply _ _ (hm hA),
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr (meanMax_pos ha ht)).ne'
      ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  let B := Prod.mk w ⁻¹' (stoppedMark a T ⁻¹' A)
  have hb : MeasurableSet B := measurable_prodMk_left (hm hA)
  change volume (B ∩ Ioo 0 (driftMax a T w)) =
    ∫⁻ k in Ioo 0 (driftMax a T w), B.indicator (fun _ => (1:ℝ≥0∞)) k
  rw [setLIntegral_indicator hb,setLIntegral_const,one_mul]

theorem rawTilt_mixture (ha : 0 < a) (ht : 0 < T) :
    (rawTilt a T).map (stopAt T) =
      wiener.map (stopAt T ∘ slopePath a) +
        ENNReal.ofReal (2*a*meanMax a T) • (markedRecords a T).map (stoppedMark a T) := by
  ext A hA
  let F := A.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator hA
  have hm := (stopAt_measurable T).comp (measurable_slopePath a)
  have hl : (rawTilt a T).map (stopAt T) A =
      ∫⁻ w, F (stopAt T w) * tiltWeight T a (pitmanPath w T) ∂wiener := by
    rw [Measure.map_apply (stopAt_measurable T) hA,rawTilt,
      withDensity_apply _ (stopAt_measurable T hA),← lintegral_indicator (stopAt_measurable T hA)]
    apply lintegral_congr
    intro w
    by_cases hw : stopAt T w ∈ A <;> simp [F,hw]
  have hi : Measurable (fun w => F (stopAt T (slopePath a w))) := hf.comp hm
  have he : (∫⁻ w, F (stopAt T (slopePath a w)) ∂wiener) =
      wiener.map (stopAt T ∘ slopePath a) A := by
    change (∫⁻ w, F ((stopAt T ∘ slopePath a) w) ∂wiener) = _
    rw [← lintegral_map hf hm]
    unfold F
    rw [lintegral_indicator hA,setLIntegral_const,one_mul]
  rw [hl,folded_wiener_identity ht ha.le hf,lintegral_add_left hi,he,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Measure.add_apply,Measure.smul_apply,
    smul_eq_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*a),mul_assoc,mark_integral ha ht hA]

end Shocks
end
