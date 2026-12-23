import Shocks.JoinedProfile
import Shocks.OpenNoise

/-! Formula (1.5), with the argument clipped to [0,T]. The first
coordinate of the input is Z and the second is B. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def openTime (T s : ℝ≥0) (x : ℝ) := min ((s:ℝ)+2*x).toNNReal T

def openProfile (T : ℝ≥0) (p : WienerPath × WienerPath) : C(ℝ,ℝ) :=
  joinedProfile (observedWings T (stopAt T (-p.1),p.2))

theorem measurable_openProfile (T : ℝ≥0) : Measurable (openProfile T) :=
  continuous_joinedProfile.measurable.comp ((measurable_observedWings T).comp
    (((stopAt_measurable T).comp measurable_fst.neg).prodMk measurable_snd))

theorem openTime_left {T s : ℝ≥0} (hs : s ≤ T) {x : ℝ} (hx : x ≤ 0) :
    openTime T s x = s - 2*(-x).toNNReal := by
  have hu : ((s:ℝ)+2*x).toNNReal ≤ s := by
    simpa using toNNReal_le_toNNReal (show (s:ℝ)+2*x ≤ s by linarith)
  rw [openTime,min_eq_left (hu.trans hs)]
  apply NNReal.eq
  change max ((s:ℝ)+2*x) 0 = max ((s:ℝ) - ((2*(-x).toNNReal:ℝ≥0):ℝ)) 0
  rw [NNReal.coe_mul,NNReal.coe_ofNat,coe_toNNReal _ (neg_nonneg.mpr hx)]
  ring_nf

theorem openTime_right (T s : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    openTime T s x = min (s+2*x.toNNReal) T := by
  unfold openTime
  congr 1
  apply NNReal.eq
  rw [coe_toNNReal _ (by positivity),NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,coe_toNNReal _ hx]

theorem observed_left (T : ℝ≥0) (z b : WienerPath) (u : ℝ≥0) :
    (observedWings T (stopAt T (-z),b)).1 u =
      b (firstMin T z-u) + z (firstMin T z-u) - b (firstMin T z) - z (firstMin T z) := by
  change reverseWindow (firstMax T (stopAt T (-z))) b u + leftWing T (stopAt T (-z)) u = _
  rw [firstMax_stopAt,stopAt_leftWing]
  simp only [leftWing,firstMin,reverseWindow,backward,ContinuousMap.neg_apply,ContinuousMap.coe_mk]
  ring

theorem observed_right (T : ℝ≥0) (z b : WienerPath) (u : ℝ≥0) :
    (observedWings T (stopAt T (-z),b)).2 u =
      b (min (firstMin T z+u) T) + z (min (firstMin T z+u) T) -
        b (firstMin T z) - z (firstMin T z) := by
  let s := firstMin T z
  have hs : s ≤ T := (firstMin_spec T z).1
  change stopAt (T-firstMax T (stopAt T (-z)))
    (brownianIncrementPath (firstMax T (stopAt T (-z))) b) u +
    rightWing T (stopAt T (-z)) u = _
  rw [rightWing,firstMax_stopAt]
  change b (s+min u (T-s)) - b s + -(-z (min (s+u) T) - -z (min s T)) =
    b (min (s+u) T) + z (min (s+u) T) - b s - z s
  rw [min_eq_left hs,add_min,add_tsub_cancel_of_le hs]
  ring

theorem openProfile_eval (T : ℝ≥0) (z b : WienerPath) (x : ℝ) :
    openProfile T (z,b) x =
      (b (openTime T (firstMin T z) x) + z (openTime T (firstMin T z) x) -
        b (firstMin T z) - z (firstMin T z)) / √2 := by
  let p := observedWings T (stopAt T (-z),b)
  have hz : p.1 0 = 0 := by unfold p; rw [observed_left,tsub_zero]; ring
  have hz' : p.2 0 = 0 := by
    unfold p
    rw [observed_right,add_zero,min_eq_left (firstMin_spec T z).1]
    ring
  change (√((2:ℝ≥0):ℝ))⁻¹ * p.1 (2*(-x).toNNReal) +
    (√((2:ℝ≥0):ℝ))⁻¹ * p.2 (2*x.toNNReal) -
    (√((2:ℝ≥0):ℝ))⁻¹ * p.1 (2*0) = _
  rw [NNReal.coe_ofNat,mul_zero,hz,mul_zero,sub_zero,div_eq_inv_mul]
  rcases le_total x 0 with h|h
  · rw [toNNReal_of_nonpos h,mul_zero,hz',mul_zero,add_zero,
      openTime_left (firstMin_spec T z).1 h,observed_left]
  rw [toNNReal_of_nonpos (neg_nonpos.mpr h),mul_zero,hz,mul_zero,zero_add,openTime_right _ _ h,
    observed_right]

end Shocks
end
