import Shocks.PairObservation
import Shocks.JointFluctuations

/-! Countability of ties and passage from a stationary pair in the shock
frame to the stationary single profile. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

variable {f g : ℝ → ℝ}

/-- A monotone gap can attain two distinct points at only countably many
levels. The rational witnesses work without any probabilistic assumptions. -/
theorem countable_ties (h : Monotone (fun x => g x - f x)) :
    Set.Countable {a : ℝ | ∃ x y : ℝ, x < y ∧ f x + a = g x ∧ f y + a = g y} := by
  apply (Set.countable_range (fun r : ℚ => g r - f r)).mono
  rintro a ⟨x,y,hxy,hx,hy⟩
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hxy
  refine ⟨r,?_⟩
  have h₁ := h hr.le
  have h₂ := h hr'.le
  dsimp only at h₁ h₂ ⊢
  linarith

theorem lemma_3_3 (h : Monotone (fun x => g x - f x)) :
    Set.Countable {a : ℝ | leftShock (fun x => f x+a) g ≠ rightShock (fun x => f x+a) g} := by
  apply (countable_ties h).mono
  intro a ha
  by_contra hn
  have hu : (zeros (fun x => f x+a) g).Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with ht|ht|ht
    · exact (hn ⟨x,y,ht,hx,hy⟩).elim
    · exact ht
    · exact (hn ⟨y,x,ht,hy,hx⟩).elim
  apply ha
  unfold leftShock rightShock
  rcases (zeros (fun x => f x+a) g).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  · rw [hu.eq_singleton_of_mem hx,csInf_singleton,csSup_singleton]

/-- The origin is the unique crossing, expressed using rational sign tests. -/
def strictFrame := {z : InitialPair | z.1 0 = z.2 0 ∧ ∀ r : ℚ, 0 < r →
    z.1 r < z.2 r ∧ z.2 (-(r:ℝ)) < z.1 (-(r:ℝ))}

theorem measurableSet_strictFrame : MeasurableSet strictFrame := by
  unfold strictFrame
  simp only [ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (isClosed_eq ?_ ?_).measurableSet
    (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.inter (isOpen_lt ?_ ?_).measurableSet (isOpen_lt ?_ ?_).measurableSet)
  all_goals fun_prop

theorem strictFrame_of_unique {z : InitialPair} (h : Crossing z.1 z.2)
    (hu : zeros z.1 z.2 = {0}) : z ∈ strictFrame := by
  have hl : leftShock z.1 z.2 = 0 := by rw [leftShock,hu,csInf_singleton]
  have hr : rightShock z.1 z.2 = 0 := by rw [rightShock,hu,csSup_singleton]
  refine ⟨show (0:ℝ) ∈ zeros z.1 z.2 by simp [hu],fun r hh => ?_⟩
  have hp : 0 < (r:ℝ) := by exact_mod_cast hh
  constructor
  · rw [← not_le,← h.right_iff,hr,not_le]
    exact hp
  · rw [← not_le,← h.left_iff,hl,not_le]
    exact neg_lt_zero.mpr hp

theorem strictFrame_unique {z : InitialPair} (h : Monotone (fun x => z.2 x - z.1 x))
    (hz : z ∈ strictFrame) : zeros z.1 z.2 = {0} := by
  ext x
  constructor
  · intro hx
    change z.1 x = z.2 x at hx
    change x = 0
    rcases lt_trichotomy x 0 with hn|he|hp
    · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (neg_pos.mpr hn)
      have hu := h (show x ≤ -(r:ℝ) by linarith)
      dsimp only at hu
      linarith [(hz.2 r (by exact_mod_cast hr)).2]
    · exact he
    · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hp
      have hu := h hr'.le
      dsimp only at hu
      linarith [(hz.2 r (by exact_mod_cast hr)).1]
  · rintro (rfl : x = 0)
    exact hz.1

theorem crossing_unique_of_recenter {z : InitialPair} (h : Crossing f g)
    (hz : z ∈ strictFrame) {b : ℝ} (he : f b = g b)
    (h₁ : ∀ x, z.1 x = recenter b f x) (h₂ : ∀ x, z.2 x = recenter b g x) :
    leftShock f g = rightShock f g := by
  have hm : Monotone (fun x => z.2 x - z.1 x) := by
    intro x y hxy
    simp only [h₁,h₂,recenter,he,sub_sub_sub_cancel_right]
    exact h.mono (by gcongr : b+x ≤ b+y)
  have hu (x : ℝ) (hx : f x = g x) : x = b := by
    have hne : x-b ∈ zeros z.1 z.2 := by
      change z.1 _ = z.2 _
      rw [h₁,h₂,recenter,recenter,he,add_sub_cancel,hx]
    rw [strictFrame_unique hm hz,mem_singleton_iff] at hne
    exact sub_eq_zero.mp hne
  exact (hu _ h.left.1).trans (hu _ h.right.1).symm


def maxPath (z : InitialPair) : C(ℝ,ℝ) :=
  ⟨fun x => max (z.1 x) (z.2 x),z.1.continuous.max z.2.continuous⟩

theorem measurable_maxPath : Measurable maxPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  exact fun x => ((ContinuousMap.measurable_eval x).comp measurable_fst).max
    ((ContinuousMap.measurable_eval x).comp measurable_snd)

/-- A pair of continuous paths representing the evolution centered at
its rightmost crossing. -/
def RightFrame (L : Field) (t : ℝ) (z w : InitialPair) :=
  let u := flow L 0 t z.1
  let v := flow L 0 t z.2
  let b := rightShock u v
  (∀ x, w.1 x = recenter b u x) ∧ ∀ x, w.2 x = recenter b v x

theorem frame_to_interface {L : Field} {C θ t : ℝ} (hb : GlobalParabolicBound L C)
    (hc : SliceContinuous L 0) (ho : Quadrangle L) (ht : 0 < t) (hθ : 0 < θ)
    {z w : InitialPair} (hz : z ∈ orderedPairs θ) (h₀ : z ∈ strictFrame)
    (hw : w ∈ strictFrame) (he : RightFrame L t z w) :
    let F := maxPath z
    let b := rightInterface L 0 t 0 F
    leftInterface L 0 t 0 F = b ∧
      (∀ x, recenter b (flow L 0 t F) x = maxPath w x) := by
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := hz
  let u := flow L 0 t (path p)
  let v := flow L 0 t (path q)
  let b := rightShock u v
  have hz : zeros (path p) (path q) = {0} := strictFrame_unique hx.1.2 h₀
  have hl : leftShock (path p) (path q) = 0 := by rw [leftShock,hz,csInf_singleton]
  have hr : rightShock (path p) (path q) = 0 := by rw [rightShock,hz,csSup_singleton]
  have h : Crossing u v := crossing_X hθ (preserve_X hb hc ho ht hx.1)
  have htip : u b = v b := h.right.1
  have hu := crossing_unique_of_recenter h hw htip he.1 he.2
  obtain ⟨h₁,h₂⟩ := proposition_2_3 hb hc ho ht hθ hx.1
  rw [hl] at h₁
  rw [hr] at h₂
  refine ⟨h₁.symm.trans (hu.trans h₂),?_⟩
  intro x
  let F := fun y => max (path p y) (path q y)
  change recenter (rightInterface L 0 t 0 F) (flow L 0 t F) x = max (w.1 x) (w.2 x)
  have hm : flow L 0 t F = fun x => max (u x) (v x) :=
    funext (flow_max (flow_regular hb hc ht p).2 (flow_regular hb hc ht q).2)
  have hh : rightInterface L 0 t 0 F = b := h₂.symm
  rw [hh,hm,he.1,he.2]
  change max (u (b+x)) (v (b+x)) - max (u b) (v b) =
    max (u (b+x)-u b) (v (b+x)-v b)
  rw [htip,max_self,max_sub_sub_right]

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}

/-- The final implication in Theorem 1.1. Pair invariance at the right
endpoint alone suffices, since unique crossing at the origin is a Borel
property inherited by the recentered paths. -/
theorem shock_of_pair_law (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    {F W : Ω → InitialPair} {ν : Measure InitialPair}
    (hf : HasLaw F ν Q) (hw : HasLaw W ν Q)
    (hx : ∀ᵐ z ∂ν, z ∈ orderedPairs θ ∧ z ∈ strictFrame)
    (he : ∀ᵐ ω ∂Q, RightFrame (landscapeValue (L ω)) t (F ω) (W ω)) :
    let f := maxPath ∘ F
    let b := fun ω => rightInterface (landscapeValue (L ω)) 0 t 0 (f ω)
    (∀ᵐ ω ∂Q, leftInterface (landscapeValue (L ω)) 0 t 0 (f ω) = b ω) ∧
    ∃ H : Ω → C(ℝ,ℝ), HasLaw H (ν.map maxPath) Q ∧
      ∀ᵐ ω ∂Q, ∀ x, recenter (b ω) (flow (landscapeValue (L ω)) 0 t (f ω)) x = H ω x := by
  intro f b
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,hσ,h⟩ := hp
  rw [← hl.map_eq] at hc
  have hz := hx
  rw [← hf.map_eq] at hx
  rw [← hw.map_eq] at hz
  have hh : ∀ᵐ ω ∂Q, leftInterface (landscapeValue (L ω)) 0 t 0 (f ω) = b ω ∧
      ∀ x, recenter (b ω) (flow (landscapeValue (L ω)) 0 t (f ω)) x = maxPath (W ω) x := by
    filter_upwards [he,ae_of_ae_map hf.aemeasurable hx,ae_of_ae_map hw.aemeasurable hz,
      ae_of_ae_map hl.aemeasurable hc,landscape_quadrangle hσ h hl] with ω hv ha hd hb ho
    exact frame_to_interface hb (landscape_slice_continuous _ _) ho ht hθ ha.1 ha.2 hd.2 hv
  exact ⟨hh.mono fun _ h => h.1, maxPath ∘ W,
    (hasLaw_map measurable_maxPath.aemeasurable).comp hw,hh.mono fun _ h => h.2⟩

end Shocks
end
