import Shocks.MeanMaximum
import Shocks.FoldRecord
import Shocks.LevelPair

/-! Inverse record levels on a finite Brownian window.
The extension outside the unit interval makes every level admissible. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def windowTime (T : ℝ≥0) (x : ℝ) := x.toNNReal * T

theorem windowTime_mono (T : ℝ≥0) : Monotone (windowTime T) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal h) zero_le

theorem continuous_windowTime (T : ℝ≥0) : Continuous (windowTime T) := by
  unfold windowTime
  fun_prop

def windowHeight (T : ℝ≥0) (w : WienerPath) (x : ℝ) :=
  recordValue w (windowTime T x) + min x 0 + max (x-1) 0

theorem continuous_windowHeight (T : ℝ≥0) :
    Continuous (Function.uncurry (windowHeight T)) :=
  ((recordValue_continuous.comp (continuous_fst.prodMk
    ((continuous_windowTime T).comp continuous_snd))).add
      (continuous_snd.min continuous_const)).add
        ((continuous_snd.sub continuous_const).max continuous_const)

theorem windowHeight_inside {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (T : ℝ≥0) (w : WienerPath) :
    windowHeight T w x = recordValue w (windowTime T x) := by
  simp [windowHeight,min_eq_right hx.1,max_eq_right (sub_nonpos.mpr hx.2)]

def windowPair (T : ℝ≥0) (w : WienerPath) : InitialPair :=
  (0,⟨windowHeight T w,(continuous_windowHeight T).comp (continuous_const.prodMk continuous_id)⟩)

theorem continuous_windowPair (T : ℝ≥0) : Continuous (windowPair T) :=
  continuous_const.prodMk (ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_windowHeight T))

theorem gap_windowPair (T : ℝ≥0) (w : WienerPath) : gapAt (windowPair T w) = windowHeight T w := by
  funext x
  exact sub_zero _

theorem proper_windowPair (T : ℝ≥0) (w : WienerPath) : ProperGap (windowPair T w) := by
  constructor <;> rw [gap_windowPair]
  · intro x y hxy
    exact add_le_add (add_le_add (recordValue_mono w (windowTime_mono T hxy))
      (min_le_min_right _ hxy)) (max_le_max (sub_le_sub hxy (le_refl 1)) le_rfl)
  · apply tendsto_atBot.mpr
    intro a
    filter_upwards [eventually_le_atBot (0:ℝ),eventually_le_atBot (a-recordValue w 0)] with x h hx
    simp only [windowHeight,windowTime,toNNReal_of_nonpos h,zero_mul,min_eq_left h,
      max_eq_right (by linarith : x-1 ≤ 0),add_zero]
    linarith
  · apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (a-w 0+1)] with x h hx
    simp only [windowHeight,min_eq_right (by linarith : 0 ≤ x),
      max_eq_left (by linarith : 0 ≤ x-1),add_zero]
    linarith [le_recordValue w (show 0 ≤ windowTime T x from zero_le)]

def recordCut (a : ℝ) (T : ℝ≥0) (p : WienerPath × ℝ) :=
  levelPoint (windowPair T (slopePath a p.1)) p.2

theorem measurable_recordCut (a : ℝ) (T : ℝ≥0) : Measurable (recordCut a T) :=
  by
    let f := fun p : WienerPath × ℝ => (windowPair T (slopePath a p.1),p.2)
    have hm : Measurable f := (((continuous_windowPair T).measurable.comp
      ((measurable_slopePath a).comp measurable_fst)).prodMk measurable_snd)
    change Measurable ((fun p : InitialPair × ℝ => levelPoint p.1 p.2) ∘ f)
    exact measurable_levelPoint.comp hm

theorem recordCut_iff (a : ℝ) (T : ℝ≥0) (w : WienerPath) (k x : ℝ) :
    x ≤ recordCut a T (w,k) ↔ windowHeight T (slopePath a w) x ≤ k := by
  rw [recordCut,(proper_windowPair _ _).point_iff,gap_windowPair]

theorem recordCut_mem (a : ℝ) (T : ℝ≥0) {w : WienerPath} (hw : w 0 = 0) (k : ℝ) :
    recordCut a T (w,k) ∈ Ico 0 1 ↔ k ∈ Ico 0 (driftMax a T w) := by
  have he : recordValue (slopePath a w) 0 = 0 := by
    have hz : Iic (0:ℝ≥0) = {0} := Iic_bot
    simp [recordValue,hz,slopePath,hw]
  rw [mem_Ico,recordCut_iff,lt_iff_not_ge,recordCut_iff,not_le,
    windowHeight_inside (left_mem_Icc.mpr zero_le_one),
    windowHeight_inside (right_mem_Icc.mpr zero_le_one)]
  simp [windowTime,he,driftMax]

end Shocks
end
