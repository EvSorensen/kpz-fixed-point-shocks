import Shocks.RightModel

/-! Reconstruct the two input rows on the past half-line. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology Real
open scoped NNReal
noncomputable section
namespace Shocks

abbrev InputRows := PinnedPath × PinnedPath

def pastRow (a : ℝ) (w : WienerPath) : PinnedPath :=
  ⟨⟨fun x => √2 * (w (-x).toNNReal - w 0) + 2*a*x,by fun_prop⟩,by simp⟩

theorem measurable_pastRow (a : ℝ) : Measurable (pastRow a) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (measurable_const.mul ((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _))).add measurable_const

theorem pastRow_eq (a : ℝ) (p : PinnedPath) {x : ℝ} (hx : x ≤ 0) :
    pastRow a (leftSide (centerLine a p)) x = p x := by
  change √2 * ((√2)⁻¹ * (p (-((-x).toNNReal:ℝ)) - 2*a*(-((-x).toNNReal:ℝ))) -
    (√2)⁻¹ * (p (-(↑(0:ℝ≥0):ℝ)) - 2*a*(-(↑(0:ℝ≥0):ℝ)))) + 2*a*x = p x
  rw [Real.coe_toNNReal _ (neg_nonneg.mpr hx),neg_neg,NNReal.coe_zero,neg_zero,p.2]
  field_simp
  ring

def pastRows (θ : ℝ) (w : WienerPair) : InputRows :=
  (pastRow (-θ) w.1,pastRow θ w.2)

theorem measurable_pastRows (θ : ℝ) : Measurable (pastRows θ) :=
  ((measurable_pastRow _).comp measurable_fst).prodMk ((measurable_pastRow _).comp measurable_snd)

def pastTest (s u : ℝ) (p : InputRows) :=
  (leftSide p.1.val,gapAt (queuePair p) u - gapAt (queuePair p) s)

theorem measurable_pastTest (s u : ℝ) : Measurable (pastTest s u) := by
  have hm (t) : Measurable (fun p => gapAt (queuePair p) t) :=
    ((ContinuousMap.measurable_eval t).comp measurable_queuePair.snd).sub
      ((ContinuousMap.measurable_eval t).comp measurable_queuePair.fst)
  exact (continuous_leftSide.measurable.comp
    (measurable_subtype_coe.comp measurable_fst)).prodMk ((hm u).sub (hm s))

theorem pastTest_eq {p : InputRows} {a b θ s u : ℝ} (ha : has_left_slope p.1 a)
    (hb : has_left_slope p.2 b) (hab : a < b) (hs : s ≤ 0) (hu : u ≤ 0) :
    pastTest s u (pastRows θ (splitLines (-θ) θ p).1) = pastTest s u p := by
  let q := pastRows θ (splitLines (-θ) θ p).1
  have h₁ (x) (hx : x ≤ 0) : q.1 x = p.1 x := pastRow_eq _ _ hx
  have h₂ (x) (hx : x ≤ 0) : q.2 x = p.2 x := pastRow_eq _ _ hx
  have h₁' : has_left_slope q.1 a := by
    apply ha.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    rw [h₁ x hx]
  have h₂' : has_left_slope q.2 b := by
    apply hb.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    rw [h₂ x hx]
  have he (x) (hx : x ≤ 0) :
      pastMax ((q.2 : ℝ → ℝ)-q.1) x = pastMax ((p.2 : ℝ → ℝ)-p.1) x := by
    unfold pastMax
    apply congrArg sSup
    apply Set.image_congr
    intro y hy
    simp only [Pi.sub_apply,h₁ y (le_trans hy hx),h₂ y (le_trans hy hx)]
  have hg (x) (hx : x ≤ 0) : gapAt (queuePair q) x = gapAt (queuePair p) x := by
    rw [queue_gap (queue_slopes h₁' h₂' hab).1,queue_gap (queue_slopes ha hb hab).1,
      he x hx,he 0 le_rfl]
  exact Prod.ext (ContinuousMap.ext fun t => h₁ _ (neg_nonpos.mpr t.2))
    (congrArg₂ (· - ·) (hg u hu) (hg s hs))

end Shocks
end
