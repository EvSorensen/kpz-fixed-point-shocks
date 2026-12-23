import Shocks.TiltMass

/-! Distribution of the first maximum as a fraction of the window length. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T t : ℝ≥0}

/-- For zero duration the weight is one almost surely. We retain
the whole Brownian path as the underlying sample space. -/
def tiltedDriver (ha : 0 ≤ a) (T : ℝ≥0) : ProbabilityMeasure WienerPath :=
  ⟨if 0 < T then (ENNReal.ofReal (tiltMass a T))⁻¹ • rawTilt a T else wiener,by
    split
    · rename_i h
      constructor
      rw [Measure.smul_apply,smul_eq_mul,rawTilt_mass ha h]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (tiltMass_pos ha h)).ne'
        ENNReal.ofReal_ne_top
    · infer_instance⟩

theorem tiltedDriver_eq (ha : 0 ≤ a) (ht : 0 < T) :
    (tiltedDriver ha T).toMeasure = (ENNReal.ofReal (tiltMass a T))⁻¹ • rawTilt a T := by
  exact ite_eq_left ht

theorem firstBy_probability (ha : 0 ≤ a) (ht : 0 < t) (hle : t ≤ T) :
    (tiltedDriver ha T).toMeasure.real (firstBy T t) =
      (wiener.real (slopePath a ⁻¹' firstBy T t) + 2*a*meanMax a t) / tiltMass a T := by
  have hT := ht.trans_le hle
  have hm := (mul_nonneg ha t.2).trans (meanMax_lower ha ht)
  rw [Measure.real_def,tiltedDriver_eq ha hT,Measure.smul_apply,smul_eq_mul,rawTilt_firstBy ha ht hle,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (tiltMass_pos ha hT).le,
    ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*a),ENNReal.toReal_ofReal hm,
    Measure.real_def,div_eq_inv_mul]

theorem tiltMass_rate (ha : 0 ≤ a) :
    Tendsto (fun T : ℝ≥0 => tiltMass a T / (T:ℝ)) atTop (𝓝 (2*a*a)) := by
  have h : Tendsto (fun T : ℝ≥0 => 1/(T:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  simpa only [tiltMass,add_div,mul_div_assoc,zero_add] using
    h.add ((meanMax_rate ha).const_mul (2*a))

theorem fraction_firstBy (ha : 0 < a) {s : ℝ≥0} (hs : 0 < s) (hs' : s ≤ 1) :
    Tendsto (fun T => (tiltedDriver ha.le T).toMeasure.real (firstBy T (s*T)))
      atTop (𝓝 (s:ℝ)) := by
  let f := fun T => wiener.real (slopePath a ⁻¹' firstBy T (s*T))
  have hz : Tendsto (fun T => f T / (T:ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun T : ℝ≥0 => 1/(T:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun T => div_nonneg measureReal_nonneg T.2)
      (fun T => div_le_div_of_nonneg_right measureReal_le_one T.2)
  have hm := ((meanMax_rate ha.le).comp (tendsto_id.const_mul_atTop hs)).mul_const (s:ℝ)
  have hc := (hz.add (hm.const_mul (2*a))).div (tiltMass_rate ha.le) (by positivity)
  rw [show (0 + 2*a * (a * (s:ℝ))) / (2*a*a) = (s:ℝ) by field_simp; ring] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T hT
  rw [firstBy_probability ha.le (mul_pos hs hT) (mul_le_of_le_one_left zero_le hs')]
  change (f T / (T:ℝ) + 2*a * (meanMax a (s*T) / ((s*T:ℝ≥0):ℝ) * s)) /
    (tiltMass a T / T) = (f T + 2*a*meanMax a (s*T)) / tiltMass a T
  have h₁ : (0:ℝ) < s := hs
  have h₂ : (0:ℝ) < T := hT
  have h₃ := tiltMass_pos ha.le hT
  rw [NNReal.coe_mul]
  field_simp

end Shocks
end
