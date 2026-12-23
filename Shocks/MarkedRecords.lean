import Shocks.RecordWindow
import Shocks.LevelWindow

/-! The law of a Brownian path marked by a uniformly sampled record
level, with path bias proportional to its terminal record. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def markedRecords (a : ℝ) (T : ℝ≥0) : Measure (WienerPath × ℝ) :=
  levelWindow wiener (recordCut a T) (ENNReal.ofReal (meanMax a T))⁻¹

theorem meanMax_pos (ha : 0 < a) (ht : 0 < T) : 0 < meanMax a T :=
  (mul_pos ha (show 0 < (T:ℝ) from ht)).trans_le (meanMax_lower ha.le ht)

theorem markedRecords_apply (a : ℝ) (T : ℝ≥0) {A : Set (WienerPath × ℝ)}
    (hA : MeasurableSet A) :
    markedRecords a T A = (ENNReal.ofReal (meanMax a T))⁻¹ *
      ∫⁻ w, volume ((Prod.mk w ⁻¹' A) ∩ Ioo 0 (driftMax a T w)) ∂wiener := by
  have hm : MeasurableSet (recordCut a T ⁻¹' Ico 0 1) := measurable_recordCut a T measurableSet_Ico
  rw [markedRecords,levelWindow,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,
    Measure.prod_apply (hA.inter hm)]
  congr 1
  apply lintegral_congr_ae
  have hw : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  filter_upwards [hw] with w h
  have he : Prod.mk w ⁻¹' (recordCut a T ⁻¹' Ico 0 1) = Ico 0 (driftMax a T w) :=
    Set.ext (recordCut_mem a T h)
  rw [preimage_inter,he]
  exact measure_congr (EventuallyEqSet.inter EventuallyEq.rfl Ioo_ae_eq_Ico.symm)

theorem markedRecords_probability (ha : 0 < a) (ht : 0 < T) :
    IsProbabilityMeasure (markedRecords a T) := by
  constructor
  rw [markedRecords_apply a T MeasurableSet.univ]
  simp only [preimage_univ,univ_inter,volume_Ioo,sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_driftMax ha.le ht) (driftMax_nonneg a T)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (meanMax_pos ha ht)).ne'
    ENNReal.ofReal_ne_top

end Shocks
end
