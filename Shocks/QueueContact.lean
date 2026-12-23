import Shocks.CrossingLaw
import Shocks.PitmanPath

/-! A sampled level is a contact point of the queue. At contact,
the upper line to its right is a sum path plus a Pitman transform. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

def queuePair (p : PinnedPath × PinnedPath) : InitialPair :=
  (p.1.val,(queue p).2.val)

theorem measurable_queuePair : Measurable queuePair :=
  (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_queue.snd)

theorem queue_gap {B Z : PinnedPath} (h : queue_domain B Z) (t : ℝ) :
    gapAt (queuePair (B,Z)) t =
      pastMax ((Z : ℝ → ℝ) - B) t - pastMax ((Z : ℝ → ℝ) - B) 0 := by
  change (queue (B,Z)).2 t - B t = _
  rw [queue_phi h]
  ring

theorem record_contact {f : ℝ → ℝ} (hf : Continuous f) (ht : Tendsto f atBot atBot)
    {x : ℝ} (hx : ∀ y > x, pastMax f x < pastMax f y) : f x = pastMax f x := by
  have hle (t : ℝ) (h : t ≤ x) : f t ≤ pastMax f x :=
    le_csSup (past_bdd hf ht x) ⟨t,h,rfl⟩
  refine le_antisymm (hle _ le_rfl) (le_of_not_gt fun he => ?_)
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hf.tendsto x).eventually (gt_mem_nhds he))
  have h' : x < x + ε/2 := by linarith
  apply (hx _ h').not_ge
  apply csSup_le
  · exact (nonempty_Iic.image f)
  rintro _ ⟨y,hy,rfl⟩
  rcases le_or_gt y x with h|h
  · exact hle y h
  exact le_of_lt (hδ (y := y) (by
    rw [Real.dist_eq,abs_lt]
    change y ≤ x+ε/2 at hy
    constructor <;> linarith))

theorem queue_contact {B Z : PinnedPath} (h : queue_domain B Z)
    (hg : ProperGap (queuePair (B,Z))) (a : ℝ) :
    let x := levelPoint (queuePair (B,Z)) a
    Z x - B x = pastMax ((Z : ℝ → ℝ) - B) x := by
  apply record_contact (Z.val.continuous.sub B.val.continuous) (queue_tail h)
  intro y hy
  have he : a < gapAt (queuePair (B,Z)) y := lt_of_not_ge fun hh =>
    hy.not_ge ((hg.point_iff a y).mpr hh)
  have hh := hg.at_level a
  rw [queue_gap h] at he hh
  linarith

end Shocks
end
