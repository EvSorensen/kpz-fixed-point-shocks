import Shocks.QueueContact
import StationaryHorizon.WienerRotation

/-! At a sampled crossing, the upper line on the right can be
read from the future increments of the input rows alone. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

def rightSide (p : C(ℝ,ℝ)) : WienerPath :=
  ⟨fun t => p t,p.continuous.comp NNReal.continuous_coe⟩

def leftSide (p : C(ℝ,ℝ)) : WienerPath :=
  ⟨fun t => p (-(t:ℝ)),p.continuous.comp NNReal.continuous_coe.neg⟩

theorem continuous_rightSide : Continuous rightSide := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.eval (NNReal.continuous_coe.comp continuous_snd)

theorem continuous_leftSide : Continuous leftSide := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.eval (NNReal.continuous_coe.comp continuous_snd).neg

def rightProfile (p : WienerPair) : WienerPath :=
  (1/2:ℝ) • (p.1+p.2) + pitmanPath ((1/2:ℝ) • (p.2-p.1))

theorem continuous_rightProfile : Continuous rightProfile := by
  unfold rightProfile
  exact ((continuous_const (y := (1/2:ℝ))).smul (continuous_fst.add continuous_snd)).add
    (continuous_pitmanPath.comp ((continuous_const (y := (1/2:ℝ))).smul (continuous_snd.sub continuous_fst)))

def freshRight (x : ℝ) (p : PinnedPath × PinnedPath) :=
  rightProfile (rightSide (viewAt x p.1.val),rightSide (viewAt x p.2.val))

theorem continuous_freshRight : Continuous (Function.uncurry freshRight) := by
  exact continuous_rightProfile.comp
    ((continuous_rightSide.comp (continuous_viewAt.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd.fst)))).prodMk
    (continuous_rightSide.comp (continuous_viewAt.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd.snd)))))

theorem record_after_contact {f : ℝ → ℝ} (hf : Continuous f) (ht : Tendsto f atBot atBot)
    {x : ℝ} (hx : f x = pastMax f x) {w : WienerPath}
    (hw : ∀ s : ℝ≥0, 2 * w s = f (x+s) - f x) (t : ℝ≥0) :
    2 * recordValue w t = pastMax f (x+t) - f x := by
  apply le_antisymm
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (recordValue_le _ _ _).mpr
    intro s hs
    have hs' : (s:ℝ) ≤ t := hs
    have hb : f (x+s) ≤ pastMax f (x+t) :=
      le_csSup (past_bdd hf ht _) ⟨x+s,show x+(s:ℝ) ≤ x+t by linarith,rfl⟩
    linarith [hw s]
  rw [sub_le_iff_le_add]
  apply csSup_le (nonempty_Iic.image f)
  rintro _ ⟨u,hu,rfl⟩
  change u ≤ x + t at hu
  rcases le_or_gt u x with h|h
  · have h₀ := hw 0
    simp only [NNReal.coe_zero,add_zero,sub_self] at h₀
    have he : f u ≤ pastMax f x := le_csSup (past_bdd hf ht _) ⟨u,h,rfl⟩
    linarith [le_recordValue w (show 0 ≤ t from zero_le)]
  let s := (u-x).toNNReal
  have hs : (s:ℝ) = u-x := Real.coe_toNNReal _ (sub_nonneg.mpr h.le)
  have hs' : s ≤ t := show (s:ℝ) ≤ t by linarith
  have he := hw s
  rw [hs,add_sub_cancel] at he
  linarith [le_recordValue w hs']

theorem freshRight_at_level {B Z : PinnedPath} (h : queue_domain B Z)
    (hg : ProperGap (queuePair (B,Z))) (a : ℝ) :
    rightSide (levelPair (queuePair (B,Z)) a).2 =
      freshRight (levelPoint (queuePair (B,Z)) a) (B,Z) := by
  let x := levelPoint (queuePair (B,Z)) a
  let u := rightSide (viewAt x B.val)
  let v := rightSide (viewAt x Z.val)
  let w := (1/2:ℝ) • (v-u)
  let f := (Z : ℝ → ℝ) - B
  have hx : f x = pastMax f x := queue_contact h hg a
  have hw (s : ℝ≥0) : 2 * w s = f (x+s) - f x := by
    change 2 * (1/2 * ((Z (x+s) - Z x) - (B (x+s) - B x))) =
      (Z (x+s) - B (x+s)) - (Z x - B x)
    ring
  ext t
  have he := record_after_contact (Z.val.continuous.sub B.val.continuous) (queue_tail h) hx hw t
  change (queue (B,Z)).2 (x+t) - (queue (B,Z)).2 x =
    1/2 * ((B (x+t)-B x) + (Z (x+t)-Z x)) + (2 * recordValue w t - w t)
  rw [queue_phi h,queue_phi h]
  have hh := hw t
  simp only [f,Pi.sub_apply] at hx he hh
  linarith

end Shocks
end
