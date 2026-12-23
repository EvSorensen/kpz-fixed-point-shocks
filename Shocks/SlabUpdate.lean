import Shocks.Palm
import Shocks.Transition
import StationaryHorizon.Move

/-! A measurable update of the two profiles from one time slab. At a
crossing the vertical shift in each branch is fixed by its starting value. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Set Filter Topology

noncomputable section
namespace Shocks

local instance : Nonempty CFP := ⟨constantProfile 0⟩

def slabView (c : ℝ) (T : Sheet) : Sheet :=
  ⟨fun p => T (c+p.1,c+p.2),by fun_prop⟩

theorem continuous_slabView : Continuous (fun z : ℝ × Sheet => slabView z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ × Sheet) × (ℝ × ℝ) =>
    z.1.2 (z.1.1+z.2.1,z.1.1+z.2.2))
  fun_prop

def slabUpdate (T : Sheet) (f : C(ℝ,ℝ)) := path (step T (path_embedding.invFun f))

theorem measurable_slabUpdate : Measurable (Function.uncurry slabUpdate) :=
  by
    have h : Measurable (fun z : Sheet × C(ℝ,ℝ) => (z.1,path_embedding.invFun z.2)) :=
      measurable_fst.prodMk (path_embedding.measurable_invFun.comp measurable_snd)
    have he : Function.uncurry slabUpdate = path ∘ Function.uncurry step ∘
        (fun z : Sheet × C(ℝ,ℝ) => (z.1,path_embedding.invFun z.2)) := by
      funext p
      simp only [Function.uncurry,Function.comp_apply,slabUpdate]
    rw [he]
    exact path_embedding.measurable.comp (measurable_step.comp h)

def evolveBoth (T : Sheet) (z : InitialPair) : InitialPair :=
  (slabUpdate T z.1,slabUpdate T z.2)

theorem measurable_evolveBoth : Measurable (Function.uncurry evolveBoth) :=
  by
    have h₁ : Measurable (fun p : PairInput => (p.1,p.2.1)) := measurable_fst.prodMk measurable_snd.fst
    have h₂ : Measurable (fun p : PairInput => (p.1,p.2.2)) := measurable_fst.prodMk measurable_snd.snd
    have he : Function.uncurry evolveBoth =
        (fun p : PairInput => ((Function.uncurry slabUpdate ∘ (fun z : PairInput => (z.1,z.2.1))) p,
          (Function.uncurry slabUpdate ∘ (fun z : PairInput => (z.1,z.2.2))) p)) := by
      funext p
      simp only [Function.uncurry,Function.comp_apply,evolveBoth]
    rw [he]
    exact (measurable_slabUpdate.comp h₁).prodMk (measurable_slabUpdate.comp h₂)

def evolveFrame (T : Sheet) (z : InitialPair) : InitialPair :=
  levelPair (evolveBoth T z) 0

theorem measurable_evolveFrame : Measurable (Function.uncurry evolveFrame) :=
  by
    have h : Measurable (fun p : PairInput => (evolveBoth p.1 p.2,(0:ℝ))) :=
      measurable_evolveBoth.prodMk measurable_const
    have he : Function.uncurry evolveFrame =
        (fun w : InitialPair × ℝ => levelPair w.1 w.2) ∘
          (fun p : PairInput => (evolveBoth p.1 p.2,(0:ℝ))) := by
      funext p
      simp only [Function.uncurry,Function.comp_apply,evolveFrame]
    rw [he]
    exact measurable_levelPair.comp h

variable {g : LandscapeField} {C θ t : ℝ} {T : Sheet} {z : InitialPair}

theorem slabUpdate_eq (hb : GlobalParabolicBound (landscapeValue g) C)
    (ht : 0 < t) (p : CFP) :
    ⇑(slabUpdate (continuumLandscapeSlab 0 t ht g) (path p)) =
      flow (landscapeValue g) 0 t (path p) := by
  rw [slabUpdate,path_embedding.leftInverse_invFun _,step_eq hb ht]
  rfl

/-- The output is continuous and each of its heights is an attained maximum. -/
def ValidUpdate (T : Sheet) (f u : C(ℝ,ℝ)) :=
  ∀ x, IsGreatest (range fun y => f y + T (y,x)) (u x)

theorem valid_slabUpdate (hb : GlobalParabolicBound (landscapeValue g) C)
    (ht : 0 < t) (p : CFP) :
    let T := continuumLandscapeSlab 0 t ht g
    ValidUpdate T (path p) (slabUpdate T (path p)) := by
  intro T x
  obtain ⟨⟨y,hy⟩,hu⟩ := (flow_regular hb (landscape_slice_continuous g 0) ht p).2.spec x
  simp only [landscapeValue_eq g ht] at hy
  rw [slabUpdate_eq hb ht]
  refine ⟨⟨y,hy⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  simpa only [landscapeValue_eq g ht,T] using hu w

theorem ValidUpdate.translate {f u : C(ℝ,ℝ)} (h : ValidUpdate T f u) (c : ℝ) :
    ValidUpdate (slabView c T) (viewAt c f)
      ⟨fun x => u (c+x) - f c, by fun_prop⟩ := by
  intro x
  obtain ⟨⟨y,hy⟩,hu⟩ := h (c+x)
  constructor
  · refine ⟨y-c,?_⟩
    change f (c+(y-c)) - f c + T (c+(y-c),c+x) = u (c+x) - f c
    rw [show c+(y-c) = y by ring,← hy]
    ring
  · rintro _ ⟨y,rfl⟩
    change f (c+y) - f c + T (c+y,c+x) ≤ u (c+x) - f c
    linarith only [show f (c+y) + T (c+y,c+x) ≤ u (c+x) from hu ⟨c+y,rfl⟩]

theorem ValidUpdate.eq_update {f u : C(ℝ,ℝ)} (h : ValidUpdate T f u)
    (hf : Admissible f) (hu : Admissible u) : slabUpdate T f = u := by
  let p := pack f hf
  let q := pack u hu
  change path (step T (path_embedding.invFun (path p))) = path q
  rw [path_embedding.leftInverse_invFun _]
  have he : (fun r : ℚ => sSup (range fun y => path p y + T (y,(r:ℝ)))) = coordinates q :=
    funext fun r => (h r).csSup_eq
  rw [step,he,coordinates_embedding.leftInverse_invFun _]

theorem Slopes.shift_admissible {u : C(ℝ,ℝ)} {b : ℝ} (h : Slopes u b) (c d : ℝ) :
    Admissible (fun x => u (c+x) - d) := by
  have he := (Slopes.view (f := u) h c).admissible (viewAt c u).continuous
  intro a ha
  obtain ⟨K,hK⟩ := he a ha
  refine ⟨K+u c-d,fun x => ?_⟩
  have hx := hK x
  change u (c+x) - u c - a*x^2 ≤ K at hx
  linarith

theorem slabUpdate_shift (hb : GlobalParabolicBound (landscapeValue g) C) (ht : 0 < t)
    {p : CFP} {b : ℝ} (hp : Slopes (path p) b) (c x : ℝ) :
    let T := continuumLandscapeSlab 0 t ht g
    slabUpdate (slabView c T) (viewAt c (path p)) x = slabUpdate T (path p) (c+x) - path p c := by
  intro T
  have hf := Slopes.view (f := path p) hp c
  have hu : Slopes (slabUpdate T (path p)) b := by
    rw [slabUpdate_eq hb ht]
    exact hp.flow (path p).continuous hb (landscape_slice_continuous _ _) ht
  have he := ((valid_slabUpdate hb ht p).translate c).eq_update
    (hf.admissible (viewAt c (path p)).continuous)
    (Slopes.shift_admissible (u := slabUpdate T (path p)) hu c (path p c))
  exact DFunLike.congr_fun he x

end Shocks
end
