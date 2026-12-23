import Shocks.SlabUpdate

/-! The two identities needed to transport levels. The first compares
updates in the two coordinate systems. The second identifies the selected
output mark with the recentered evolution from the selected input mark. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Set Filter Topology
noncomputable section
namespace Shocks

def pinnedUpdate (T : Sheet) (z : InitialPair) := pairAt 0 (evolveBoth T z)
def gapOffset (T : Sheet) (z : InitialPair) := gapAt (evolveBoth T z) 0

theorem measurable_pinnedUpdate : Measurable (Function.uncurry pinnedUpdate) :=
  continuous_pairAt.measurable.comp (measurable_const.prodMk measurable_evolveBoth)

theorem measurable_gapOffset : Measurable (Function.uncurry gapOffset) :=
  ((ContinuousMap.measurable_eval _).comp measurable_evolveBoth.snd).sub
    ((ContinuousMap.measurable_eval _).comp measurable_evolveBoth.fst)

theorem evolveFrame_pinned (T : Sheet) (z : InitialPair) :
    evolveFrame T z = levelPair (pinnedUpdate T z) (-gapOffset T z) := by
  have he : levelPoint (pinnedUpdate T z) (-gapOffset T z) = levelPoint (evolveBoth T z) 0 := by
    unfold levelPoint
    apply congrArg readRight
    funext x
    rw [pinnedUpdate,gapAt_pairAt,zero_add,gapOffset]
    ring
  rw [evolveFrame,levelPair,levelPair,he,pinnedUpdate,pairAt_add,zero_add]

variable {g : LandscapeField} {C θ t : ℝ} {z : InitialPair}

theorem pinnedUpdate_shift (hb : GlobalParabolicBound (landscapeValue g) C) (ht : 0 < t)
    (hz : z ∈ orderedPairs θ) (c : ℝ) :
    let T := continuumLandscapeSlab 0 t ht g
    pinnedUpdate (slabView c T) (pairAt c z) = pairAt c (pinnedUpdate T z) ∧
    gapOffset (slabView c T) (pairAt c z) =
      gapOffset T z + gapAt (pinnedUpdate T z) c - gapAt z c := by
  intro T
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := hz
  have he (x : ℝ) := slabUpdate_shift hb ht hx.1.1.1 c x
  have hf (x : ℝ) := slabUpdate_shift hb ht hx.1.1.2 c x
  dsimp only at he hf
  constructor
  · rw [pinnedUpdate,pinnedUpdate,pairAt_add,zero_add]
    simp only [viewAt] at he hf
    apply Prod.ext <;> ext x <;>
      simp only [pairAt,viewAt,evolveBoth,ContinuousMap.coe_mk,recenter,Prod.map_apply,zero_add,T]
    · rw [he,he]; ring
    · rw [hf,hf]; ring
  · rw [pinnedUpdate,gapAt_pairAt,zero_add]
    simp only [gapOffset,gapAt,pairAt,evolveBoth,Prod.map_apply,T]
    rw [he,hf,add_zero]
    ring

theorem evolveFrame_levelPair (hb : GlobalParabolicBound (landscapeValue g) C) (ht : 0 < t)
    (hz : z ∈ orderedPairs θ) (h : ProperGap z)
    (hu : ProperGap (pinnedUpdate (continuumLandscapeSlab 0 t ht g) z)) (a : ℝ) :
    let T := continuumLandscapeSlab 0 t ht g
    evolveFrame (slabView (levelPoint z a) T) (levelPair z a) =
      levelPair (pinnedUpdate T z) (a-gapOffset T z) := by
  intro T
  obtain ⟨he,hf⟩ := pinnedUpdate_shift hb ht hz (levelPoint z a)
  rw [evolveFrame_pinned,show levelPair z a = pairAt (levelPoint z a) z from rfl,he,hf,h.at_level]
  rw [show -(gapOffset T z + gapAt (pinnedUpdate T z) (levelPoint z a) - a) =
    a - gapOffset T z - gapAt (pinnedUpdate T z) (levelPoint z a) by ring,
    hu.levelPair_shift]

theorem evolveFrame_right (hb : GlobalParabolicBound (landscapeValue g) C)
    (ho : Quadrangle (landscapeValue g)) (ht : 0 < t)
    (hθ : 0 < θ) (hz : z ∈ orderedPairs θ) :
    RightFrame (landscapeValue g) t z (evolveFrame (continuumLandscapeSlab 0 t ht g) z) := by
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := hz
  let T := continuumLandscapeSlab 0 t ht g
  let w := evolveBoth T (path p,path q)
  have he : ⇑w.1 = flow (landscapeValue g) 0 t (path p) := slabUpdate_eq hb ht p
  have hf : ⇑w.2 = flow (landscapeValue g) 0 t (path q) := slabUpdate_eq hb ht q
  have hc : Crossing w.1 w.2 := by
    rw [he,hf]
    exact crossing_X hθ (preserve_X hb (landscape_slice_continuous _ _) ho ht hx.1)
  have hu : zeros (fun _ => 0) (fun x => gapAt w x - 0) = zeros w.1 w.2 := by
    ext x
    change 0 = w.2 x - w.1 x - 0 ↔ w.1 x = w.2 x
    rw [sub_zero,eq_comm,sub_eq_zero,eq_comm]
  have hr : Crossing (fun _ => 0) (fun x => gapAt w x - 0) := by
    refine ⟨by simpa only [sub_zero,gapAt] using hc.mono,?_,?_⟩
    · rw [leftShock,hu]; exact hc.left
    · rw [rightShock,hu]; exact hc.right
  have ha : levelPoint w 0 = rightShock w.1 w.2 := by
    rw [levelPoint,(recover_edges hr).2,rightShock,hu]
    rfl
  change RightFrame (landscapeValue g) t (path p,path q) (pairAt (levelPoint w 0) w)
  dsimp only [RightFrame]
  rw [← he,← hf,ha]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

end Shocks
end
