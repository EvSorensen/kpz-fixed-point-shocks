import Shocks.Feller
import StationaryHorizon.Semigroup

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

def constantProfile (c : ℝ) : CFP :=
  pack (ContinuousMap.const ℝ c) (by
    intro a ha
    exact ⟨c,fun x => sub_le_self c (by positivity)⟩)

def sumProfile (p q : CFP) : CFP :=
  pack (path p + path q) (by
    intro a ha
    obtain ⟨A,hA⟩ := path_admissible p (a/2) (half_pos ha)
    obtain ⟨B,hB⟩ := path_admissible q (a/2) (half_pos ha)
    refine ⟨A+B,fun x => ?_⟩
    change path p x + path q x - a*x^2 ≤ _
    linarith [hA x,hB x])

variable {n : ℕ}

/-- Only additivity and the action on constants are used in the projection law. -/
structure Centering (g : (Fin n → CFP) → Fin n → ℝ) : Prop where
  continuous : Continuous g
  additive : ∀ p q, g (fun i => sumProfile (p i) (q i)) = g p + g q
  constants : ∀ p, g (fun i => constantProfile (g p i)) = g p

theorem Centering.cancel {g : (Fin n → CFP) → Fin n → ℝ} (h : Centering g)
    (p q : Fin n → CFP) :
    project g (fun i => lowerBy (p i) (g q i)) = project g p := by
  let f := fun i => lowerBy (p i) (g q i)
  have he : (fun i => sumProfile (f i) (constantProfile (g q i))) = p := by
    funext i
    apply path_injective
    ext x
    change path (p i) x - g q i + g q i = path (p i) x
    exact sub_add_cancel _ _
  have hg := h.additive f (fun i => constantProfile (g q i))
  rw [he,h.constants] at hg
  funext i
  apply path_injective
  ext x
  change path (p i) x - g q i - g f i = path (p i) x - g p i
  have h₁ : g p i = g f i + g q i := congrFun hg i
  linarith

def coordinates (p : CFP) (r : ℚ) := path p (r:ℝ)

theorem coordinates_embedding : MeasurableEmbedding coordinates := by
  have hc : Continuous coordinates := continuous_pi fun r =>
    (continuous_eval_const (r:ℝ)).comp continuous_path
  apply hc.measurableEmbedding
  intro p q he
  apply path_injective
  apply ContinuousMap.ext
  exact congrFun (Rat.denseRange_cast.equalizer (path p).continuous (path q).continuous he)

local instance : Nonempty CFP := ⟨constantProfile 0⟩

abbrev Sheet := C(ℝ × ℝ,ℝ)

/-- Reconstruct a profile from countably many values. This makes the
transition a measurable function of precisely one slab and its input. -/
def step (T : Sheet) (p : CFP) : CFP :=
  coordinates_embedding.invFun (fun r : ℚ =>
    sSup (range fun y => path p y + T (y,(r:ℝ))))

theorem measurable_step : Measurable (Function.uncurry step) := by
  apply coordinates_embedding.measurable_invFun.comp
  apply Measurable.of_eval
  intro r
  exact measurable_variational_value (F := fun z : Sheet × CFP =>
    fun y => path z.2 y + z.1 (y,(r:ℝ))) (fun y =>
      ((continuous_eval_const y).comp (continuous_path.comp continuous_snd)).add
        ((continuous_eval_const _).comp continuous_fst))

theorem step_eq {L : LandscapeField} {C s t : ℝ} (h : GlobalParabolicBound (landscapeValue L) C)
    (hst : s < t) (p : CFP) :
    step (continuumLandscapeSlab s t hst L) p =
      evolveProfile h (landscape_slice_continuous L s) hst p := by
  let u := evolveProfile h (landscape_slice_continuous L s) hst p
  have he : (fun r : ℚ => sSup (range fun y => path p y +
      continuumLandscapeSlab s t hst L (y,(r:ℝ)))) = coordinates u := by
    funext r
    change _ = flow (landscapeValue L) s t (path p) r
    rw [flow_eq_score_sup (flow_regular h (landscape_slice_continuous L s) hst p).2]
    simp only [landscapeValue_eq L hst]
  unfold step
  rw [he]
  exact coordinates_embedding.leftInverse_invFun _

def transition (g : (Fin n → CFP) → Fin n → ℝ) (T : Sheet) (p : Fin n → CFP) :=
  project g (fun i => step T (p i))

theorem measurable_transition {g : (Fin n → CFP) → Fin n → ℝ} (hg : Continuous g) :
    Measurable (Function.uncurry (transition g)) :=
  (continuous_project hg).measurable.comp (Measurable.of_eval fun i =>
    measurable_step.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem transition_comp {g : (Fin n → CFP) → Fin n → ℝ} (hg : Centering g)
    {L : LandscapeField} {C s r t : ℝ} (hb : GlobalParabolicBound (landscapeValue L) C)
    (hm : MetricComposition (landscapeValue L)) (hsr : s < r) (hrt : r < t)
    (p : Fin n → CFP) :
    transition g (continuumLandscapeSlab r t hrt L)
      (transition g (continuumLandscapeSlab s r hsr L) p) =
      transition g (continuumLandscapeSlab s t (hsr.trans hrt) L) p := by
  let U := fun i => step (continuumLandscapeSlab s r hsr L) (p i)
  let V := fun i => step (continuumLandscapeSlab s t (hsr.trans hrt) L) (p i)
  have he : (fun i => step (continuumLandscapeSlab r t hrt L) (project g U i)) =
      fun i => lowerBy (V i) (g U i) := by
    funext i
    apply path_injective
    ext x
    rw [step_eq hb]
    change flow (landscapeValue L) r t (path (project g U i)) x = path (V i) x - g U i
    unfold V
    rw [step_eq hb]
    have h₁ := (flow_regular hb (landscape_slice_continuous L s) hsr (p i)).2
    have h₂ := (flow_regular hb (landscape_slice_continuous L s) (hsr.trans hrt) (p i)).2
    have h₃ := (flow_regular hb (landscape_slice_continuous L r) hrt (project g U i)).2
    refine evolve_composition hm hsr hrt h₁ h₂ h₃ (c := g U i) ?_ x
    intro z
    change ((path (U i) z - g U i : ℝ) : EReal) = _
    unfold U
    rw [step_eq hb]
    rfl
  change project g (fun i => step _ (project g U i)) = project g V
  rw [he]
  exact hg.cancel V U

end Shocks
end
