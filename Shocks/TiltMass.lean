import Shocks.FoldedWiener
import Shocks.MeanMaximum
import Shocks.FirstMaximum

/-! Finite-window law of the first maximizer under the Pitman tilt. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T t : ℝ≥0}

def rawTilt (a : ℝ) (T : ℝ≥0) :=
  wiener.withDensity (fun w => tiltWeight T a (pitmanPath w T))

def firstBy (T t : ℝ≥0) : Set WienerPath := {w | firstMax T w ≤ t}

theorem measurableSet_firstBy (T t : ℝ≥0) : MeasurableSet (firstBy T t) :=
  measurable_firstMax T measurableSet_Iic

theorem fold_firstBy {w : WienerPath} (hw : w 0 = 0) (ht : t ≤ T) :
    (∫⁻ k in Ioo 0 (recordValue w T), (firstBy T t).indicator (fun _ => (1 : ℝ≥0∞))
        (stopAt T (foldRecord k w))) = ENNReal.ofReal (recordValue w t) := by
  classical
  have he : Ioc 0 (recordValue w t) ∩ Ioc 0 (recordValue w T) = Ioc 0 (recordValue w t) :=
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right (recordValue_mono w ht))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  trans ∫⁻ k in Ioc 0 (recordValue w T), (Ioc 0 (recordValue w t)).indicator (fun _ => (1:ℝ≥0∞)) k
  · apply setLIntegral_congr_fun measurableSet_Ioc
    intro k hk
    have h : stopAt T (foldRecord k w) ∈ firstBy T t ↔ k ∈ Ioc 0 (recordValue w t) := by
      rw [firstBy,mem_ofPred_eq,firstMax_stopAt,firstMax_fold_le (hw.trans_le hk.1.le) hk.2 ht,
        mem_Ioc,and_iff_right hk.1]
    simp only [indicator,h]
  rw [setLIntegral_indicator measurableSet_Ioc,he,setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero]

theorem rawTilt_firstBy (ha : 0 ≤ a) (ht : 0 < t) (hle : t ≤ T) :
    rawTilt a T (firstBy T t) = wiener ((slopePath a) ⁻¹' firstBy T t) +
      ENNReal.ofReal (2*a) * ENNReal.ofReal (meanMax a t) := by
  let F := (firstBy T t).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator (measurableSet_firstBy T t)
  have he (w : WienerPath) : F (stopAt T w) = F w := by
    simp only [F,indicator,firstBy,mem_ofPred_eq,firstMax_stopAt]
    rfl
  have hw : ∀ᵐ w ∂wiener, slopePath a w 0 = 0 := by
    simpa [slopePath] using! DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  have hl : rawTilt a T (firstBy T t) =
      ∫⁻ w, F (stopAt T w) * tiltWeight T a (pitmanPath w T) ∂wiener := by
    rw [rawTilt,withDensity_apply _ (measurableSet_firstBy T t),← lintegral_indicator
      (measurableSet_firstBy T t)]
    apply lintegral_congr
    intro w
    rw [he]
    simp only [F,indicator]
    split <;> simp
  have hi := (measurable_driftMax a t).ennreal_ofReal
  rw [hl,folded_wiener_identity (ht.trans_le hle) ha hf]
  trans ∫⁻ w, F (slopePath a w) + ENNReal.ofReal (2*a) *
    ENNReal.ofReal (driftMax a t w) ∂wiener
  · apply lintegral_congr_ae
    filter_upwards [hw] with w h
    rw [he,fold_firstBy h hle]
    rfl
  have hi' : Measurable (fun w => ENNReal.ofReal (2*a) * ENNReal.ofReal (driftMax a t w)) := measurable_const.mul hi
  rw [lintegral_add_right _ hi',lintegral_const_mul _ hi,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_driftMax ha ht) (driftMax_nonneg a t)]
  have hm := measurable_slopePath a (measurableSet_firstBy T t)
  change (∫⁻ w, ((slopePath a) ⁻¹' firstBy T t).indicator (fun _ => (1:ℝ≥0∞)) w ∂wiener) + _ = _
  rw [lintegral_indicator hm,setLIntegral_const,one_mul]
  rfl

def tiltMass (a : ℝ) (T : ℝ≥0) : ℝ := 1 + 2*a*meanMax a T

theorem tiltMass_pos (ha : 0 ≤ a) (ht : 0 < T) : 0 < tiltMass a T := by
  have hm := (mul_nonneg ha T.2).trans (meanMax_lower ha ht)
  unfold tiltMass
  positivity

theorem rawTilt_mass (ha : 0 ≤ a) (ht : 0 < T) :
    rawTilt a T univ = ENNReal.ofReal (tiltMass a T) := by
  have he : firstBy T T = univ := eq_univ_of_forall fun w => (firstMax_spec T w).1
  have hm := (mul_nonneg ha T.2).trans (meanMax_lower ha ht)
  have h := rawTilt_firstBy ha ht (le_refl T)
  rw [he,preimage_univ,show wiener univ = 1 from measure_univ] at h
  rw [h,tiltMass,ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*a)]

end Shocks
end
