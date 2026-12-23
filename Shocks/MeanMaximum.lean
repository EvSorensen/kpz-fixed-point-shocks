import Shocks.WienerTilt
import StationaryHorizon.UnitMaximum
import StationaryHorizon.ExitBlock
import StationaryHorizon.RecordPath

/-! Linear growth of the mean maximum of Brownian motion with positive drift. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def driftMax (a : ℝ) (T : ℝ≥0) (w : WienerPath) := recordValue (slopePath a w) T

theorem measurable_driftMax (a : ℝ) (T : ℝ≥0) : Measurable (driftMax a T) :=
  recordValue_continuous.measurable.comp ((measurable_slopePath a).prodMk measurable_const)

theorem driftMax_nonneg (a : ℝ) (T : ℝ≥0) : ∀ᵐ w ∂wiener, 0 ≤ driftMax a T w := by
  have hw : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  filter_upwards [hw] with w hw
  simpa [driftMax,slopePath,hw] using le_recordValue (slopePath a w) (show 0 ≤ T from zero_le)

theorem driftMax_upper (ha : 0 ≤ a) (ht : 0 < T) (w : WienerPath) :
    driftMax a T w ≤ a*T + √(T:ℝ) * unitMax (unitScale T w) := by
  apply (recordValue_le _ _ _).mpr
  intro u hu
  have h := (unitMax_le _ (unitMax_nonneg (unitScale T w))).mp le_rfl (u/T)
    (div_le_one_of_le₀ hu zero_le)
  change (√(T:ℝ))⁻¹ * w (T*(u/T)) ≤ _ at h
  rw [mul_div_cancel₀ _ ht.ne',inv_mul_le_iff₀ (sqrt_pos.mpr (show (0:ℝ)<T from ht))] at h
  change w u + a*(u:ℝ) ≤ _
  rw [add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (show (u:ℝ) ≤ T from hu) ha) h

theorem integrable_scaled_max (ht : 0 < T) :
    Integrable (fun w => unitMax (unitScale T w)) wiener :=
  ((unitScale_preserves ht).integrable_comp measurable_unitMax.aestronglyMeasurable).mpr
    (unitMax_square.integrable (by norm_num))

theorem integrable_driftMax (ha : 0 ≤ a) (ht : 0 < T) :
    Integrable (driftMax a T) wiener := by
  refine ((integrable_const (a*(T:ℝ))).add
    ((integrable_scaled_max ht).const_mul (√(T:ℝ)))).mono'
      (measurable_driftMax _ _).aestronglyMeasurable ?_
  filter_upwards [driftMax_nonneg a T] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg hw]
  exact driftMax_upper ha ht w

def meanMax (a : ℝ) (T : ℝ≥0) := ∫ w, driftMax a T w ∂wiener

theorem meanMax_lower (ha : 0 ≤ a) (ht : 0 < T) : a*T ≤ meanMax a T := by
  have h := integral_mono ((integrable_wiener_end T).add (integrable_const (a*(T:ℝ))))
    (integrable_driftMax ha ht) (fun w => le_recordValue (slopePath a w) (le_refl T))
  have hz : (∫ w : WienerPath, w T ∂wiener) = 0 :=
    (DL.standardWienerPathLaw_isBrownian.hasLaw_eval T).integral_eq.trans integral_id_gaussianReal
  simpa only [Pi.add_apply,integral_add (integrable_wiener_end T) (integrable_const _),
    integral_const,probReal_univ,one_smul,hz,zero_add,meanMax] using! h

theorem meanMax_upper (ha : 0 ≤ a) (ht : 0 < T) :
    meanMax a T ≤ a*T + √(T:ℝ) * ∫ w, unitMax w ∂wiener := by
  have hs := unitScale_preserves ht
  have he : (∫ w, unitMax (unitScale T w) ∂wiener) = ∫ w, unitMax w ∂wiener := by
    rw [← integral_map hs.measurable.aemeasurable measurable_unitMax.aestronglyMeasurable,hs.map_eq]
  have hi := (integrable_scaled_max ht).const_mul (√(T:ℝ))
  refine (integral_mono (integrable_driftMax ha ht)
    ((integrable_const (a*(T:ℝ))).add hi) (driftMax_upper ha ht)).trans_eq ?_
  simp only [Pi.add_apply,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,integral_const_mul,he]

theorem meanMax_rate (ha : 0 ≤ a) :
    Tendsto (fun T : ℝ≥0 => meanMax a T / (T:ℝ)) atTop (𝓝 a) := by
  let C := ∫ w, unitMax w ∂wiener
  have h : Tendsto (fun T : ℝ≥0 => a + C / √(T:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (tendsto_const_nhds (x := C) |>.div_atTop
        (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T ht
    exact (le_div_iff₀ (show (0:ℝ) < T from ht)).mpr (meanMax_lower ha ht)
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T ht
  have ht' : (0:ℝ)<T := ht
  refine (div_le_iff₀ ht').mpr ((meanMax_upper ha ht).trans_eq ?_)
  change a*T + √(T:ℝ) * C = _
  have hsq := sq_sqrt ht'.le
  have hp := sqrt_pos.mpr ht'
  field_simp
  nlinarith [congrArg (fun x => C*x) hsq]

end Shocks
end
