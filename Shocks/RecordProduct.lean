import Shocks.MarkedRecords

/-! The past, viewed backwards from a sampled record, and the fresh
Brownian noise after that time. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology Function
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def backward (t : ℝ≥0) (w : WienerPath) : WienerPath :=
  ⟨fun u => w t - w (t-u), by fun_prop⟩

theorem continuous_backward : Continuous (uncurry backward) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ≥0 × WienerPath) × ℝ≥0 =>
    p.1.2 p.1.1 - p.1.2 (p.1.1-p.2))
  fun_prop

theorem continuous_forward : Continuous (uncurry brownianIncrementPath) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ≥0 × WienerPath) × ℝ≥0 =>
    p.1.2 (p.1.1 + p.2) - p.1.2 p.1.1)
  fun_prop

def recordPast (a : ℝ) (T : ℝ≥0) (x : ℝ) (w : WienerPath) :=
  backward (windowTime T x) (slopePath a w)

def recordFuture (T : ℝ≥0) (x : ℝ) (w : WienerPath) :=
  brownianIncrementPath (windowTime T x) w

theorem continuous_slopePath (a : ℝ) : Continuous (slopePath a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : WienerPath × ℝ≥0 => p.1 p.2 + a*(p.2:ℝ))
  fun_prop

theorem continuous_recordPast (a : ℝ) (T : ℝ≥0) : Continuous (uncurry (recordPast a T)) :=
  continuous_backward.comp (((continuous_windowTime T).comp continuous_fst).prodMk
    ((continuous_slopePath a).comp continuous_snd))

theorem continuous_recordFuture (T : ℝ≥0) : Continuous (uncurry (recordFuture T)) :=
  continuous_forward.comp (((continuous_windowTime T).comp continuous_fst).prodMk continuous_snd)

theorem past_stopped (a : ℝ) (T : ℝ≥0) (x : ℝ) (w : WienerPath) :
    recordPast a T x (stopAt (windowTime T x) w) = recordPast a T x w := by
  ext u
  simp [recordPast,backward,slopePath,stopAt]

theorem height_stopped (a : ℝ) (T : ℝ≥0) {u t : ℝ} (hu : u ≤ t) (w : WienerPath) :
    windowHeight T (slopePath a (stopAt (windowTime T t) w)) u =
      windowHeight T (slopePath a w) u := by
  have hh : EqOn (slopePath a (stopAt (windowTime T t) w)) (slopePath a w)
      (Iic (windowTime T u)) := by
    intro r hr
    have he : r ≤ windowTime T t := le_trans hr (windowTime_mono T hu)
    simp [slopePath,stopAt,min_eq_left he]
  unfold windowHeight recordValue
  rw [hh.image_eq]

theorem measurable_windowHeight (a : ℝ) (T : ℝ≥0) (x : ℝ) :
    Measurable (fun w => windowHeight T (slopePath a w) x) :=
  by
    change Measurable ((uncurry (windowHeight T)) ∘ fun w => (slopePath a w,x))
    exact (continuous_windowHeight T).measurable.comp ((measurable_slopePath a).prodMk measurable_const)

theorem record_independent (a : ℝ) (T : ℝ≥0) (s u t : ℝ) (hs : s ≤ u) (hu : u ≤ t) :
    IndepFun (fun w => (recordPast a T t w,windowHeight T (slopePath a w) u -
      windowHeight T (slopePath a w) s)) (recordFuture T t) wiener := by
  let f := fun w => (recordPast a T t w,windowHeight T (slopePath a w) u -
      windowHeight T (slopePath a w) s)
  have hf : Measurable f :=
    ((continuous_recordPast a T).measurable.comp (measurable_const.prodMk measurable_id)).prodMk
      ((measurable_windowHeight a T u).sub (measurable_windowHeight a T s))
  have h := (stop_shift_independent (windowTime T t)).comp hf measurable_id
  have he : f ∘ stopAt (windowTime T t) = f := by
    funext w
    simp only [comp_apply,f,past_stopped,height_stopped a T hu,height_stopped a T (hs.trans hu)]
  rw [he] at h
  exact h

def sampledPast (a : ℝ) (T : ℝ≥0) (p : WienerPath × ℝ) := recordPast a T (recordCut a T p) p.1

def sampledFuture (a : ℝ) (T : ℝ≥0) (p : WienerPath × ℝ) := recordFuture T (recordCut a T p) p.1

theorem sampled_product {a : ℝ} {T : ℝ≥0} (ha : 0 < a) (ht : 0 < T) :
    (markedRecords a T).map (fun p => (sampledPast a T p,sampledFuture a T p)) =
      ((markedRecords a T).map (sampledPast a T)).prod wiener := by
  have hp := continuous_recordPast a T
  have hf := continuous_recordFuture T
  have : IsProbabilityMeasure (levelWindow wiener (recordCut a T) (ENNReal.ofReal (meanMax a T))⁻¹) :=
    markedRecords_probability ha ht
  exact levelWindow_product (P := wiener) (G := fun x w => windowHeight T (slopePath a w) x)
    (X := recordPast a T) (Y := recordFuture T) (measurable_recordCut a T)
    (ae_of_all _ (recordCut_iff a T)) (ENNReal.ofReal (meanMax a T))⁻¹ hp.measurable hf.measurable
    (fun w => hp.comp (continuous_id.prodMk continuous_const))
    (fun w => hf.comp (continuous_id.prodMk continuous_const))
    (measurable_windowHeight a T) (fun t => ⟨(shift_wiener _).measurable.aemeasurable,
      (shift_wiener _).map_eq⟩) (record_independent a T)

end Shocks
end
