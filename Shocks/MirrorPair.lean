import Shocks.CrossingLaw
import StationaryHorizon.HorizonReflection

/-! Reflecting a pair about the midpoint of the sampling interval
exchanges the two sides of a marked crossing. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

def reversePair (z : InitialPair) : InitialPair := (reverseSpace z.2,reverseSpace z.1)

def mirrorPair (z : InitialPair) := reversePair (pairAt 1 z)

theorem measurable_reversePair : Measurable reversePair :=
  (measurable_reverseSpace.comp measurable_snd).prodMk (measurable_reverseSpace.comp measurable_fst)

theorem measurable_mirrorPair : Measurable mirrorPair :=
  measurable_reversePair.comp (continuous_pairAt.measurable.comp (measurable_const.prodMk measurable_id))

theorem gap_mirror (z : InitialPair) (x : ℝ) :
    gapAt (mirrorPair z) x = gapAt z 1 - gapAt z (1-x) := by
  change (z.1 (1 + -x) - z.1 1) - (z.2 (1 + -x) - z.2 1) = _
  unfold gapAt
  rw [sub_eq_add_neg 1 x]
  ring

variable {z : InitialPair}

theorem ProperGap.mirror (hz : ProperGap z) : ProperGap (mirrorPair z) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    rw [gap_mirror,gap_mirror]
    exact sub_le_sub le_rfl (hz.mono (by linarith))
  · rw [show gapAt (mirrorPair z) = fun x => gapAt z 1 - gapAt z (1 + -x) from funext (gap_mirror z)]
    exact tendsto_atBot_add_const_left _ (gapAt z 1) (tendsto_neg_atTop_atBot.comp (hz.high.comp
      (tendsto_atTop_add_const_left _ 1 tendsto_neg_atBot_atTop)))
  · rw [show gapAt (mirrorPair z) = fun x => gapAt z 1 - gapAt z (1 + -x) from funext (gap_mirror z)]
    exact tendsto_atTop_add_const_left _ (gapAt z 1) (tendsto_neg_atBot_atTop.comp (hz.low.comp
      (tendsto_atBot_add_const_left _ 1 tendsto_neg_atTop_atBot)))

theorem mirror_pairAt (z : InitialPair) (x : ℝ) :
    pairAt (1-x) (mirrorPair z) = reversePair (pairAt x z) := by
  apply Prod.ext <;> ext t <;>
    simp [mirrorPair,reversePair,reverseSpace,pairAt,viewAt,recenter,
      show 1 + (-t + (x - 1)) = x + -t by ring]

theorem ProperGap.mirror_mark (hz : ProperGap z) :
    ∀ᵐ a ∂(volume : Measure ℝ),
      levelPair (mirrorPair z) (gapAt z 1-a) = reversePair (levelPair z a) ∧
      ((mirrorPair z,gapAt z 1-a) ∈ unitLevels ↔ (z,a) ∈ unitLevels) := by
  have ht := (countable_ties (f := z.1) (g := z.2) hz.mono).measure_zero (volume : Measure ℝ)
  have hn : ∀ᵐ a ∂(volume : Measure ℝ), ¬ ∃ x y : ℝ, x < y ∧
      z.1 x + a = z.2 x ∧ z.1 y + a = z.2 y := by
    rw [ae_iff]
    simpa only [not_not] using ht
  have hne (b : ℝ) : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [hn,hne (gapAt z 0),hne (gapAt z 1)]
    with a ha h₀ h₁
  let x := levelPoint z a
  let y := levelPoint (mirrorPair z) (gapAt z 1-a)
  have hx : gapAt z x = a := hz.at_level a
  have hy : gapAt z (1-y) = a := by
    have h : gapAt (mirrorPair z) y = gapAt z 1-a := hz.mirror.at_level _
    rw [gap_mirror] at h
    linarith
  have he : y = 1-x := by
    have hl := (hz.point_iff a _).mpr hy.le
    change 1-y ≤ x at hl
    by_contra h
    apply ha
    exact ⟨1-y,x,lt_of_le_of_ne hl (fun e => h (by linarith)),by unfold gapAt at hy; linarith,by unfold gapAt at hx; linarith⟩
  constructor
  · change pairAt y _ = reversePair (pairAt x z)
    rw [he,mirror_pairAt]
  rw [hz.mirror.unit_iff,hz.unit_iff,gap_mirror,gap_mirror,sub_zero,sub_self,sub_self]
  simp only [mem_Ico]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith,lt_of_le_of_ne (by linarith) h₁⟩
  · rintro ⟨h,k⟩
    have h' := lt_of_le_of_ne h h₀.symm
    constructor <;> linarith

end Shocks
end
