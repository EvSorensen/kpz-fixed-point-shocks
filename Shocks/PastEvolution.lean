import Shocks.StationaryPast

open MeasureTheory ProbabilityTheory Set Filter PathLaws.DL PathLaws.DL.Draft StationaryHorizon
noncomputable section
namespace Shocks

local instance : LocallyCompactSpace LandscapeDomain :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

variable {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {μ : Measure CFP} [IsProbabilityMeasure μ]


variable {Q : Measure History}

def evalZero (p : Fin 1 → CFP) (i : Fin 1) := path (p i) 0

theorem centering_zero : Centering evalZero := by
  refine ⟨continuous_pi fun i =>
    (continuous_eval_const 0).comp (continuous_path.comp (continuous_apply i)),?_,?_⟩
  · intro p q
    rfl
  · intro p
    rfl

theorem pin_comp {g : LandscapeField} {C s t u : ℝ}
    (hb : GlobalParabolicBound (landscapeValue g) C)
    (hm : MetricComposition (landscapeValue g)) (ht : s < t) (hu : t < u) (p : CFP) :
    pin (step (continuumLandscapeSlab t u hu g)
      (pin (step (continuumLandscapeSlab s t ht g) p))) =
      pin (step (continuumLandscapeSlab s u (ht.trans hu) g) p) :=
  congrFun (transition_comp centering_zero hb hm ht hu (fun _ => p)) 0

theorem past_lt {m n : ℕ} (h : m < n) : -(n:ℝ) < -(m:ℝ) :=
  neg_lt_neg (Nat.cast_lt.mpr h)

def layer (f : History) {m n : ℕ} (h : m < n) :=
  continuumLandscapeSlab (-n) (-m) (past_lt h) (restore f)

theorem measurable_layer {m n : ℕ} (h : m < n) : Measurable (fun f => layer f h) :=
  (measurable_slab (past_lt h)).comp measurable_restore

omit [IsProbabilityMeasure μ] in
theorem StationaryPast.evolution (hh : StationaryPast P μ Q) (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ f ∂Q, ∀ m n : ℕ, ∀ h : m < n,
      pin (step (layer f h) (profile n f)) = profile m f := by
  obtain ⟨C,_,hb⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,_,h⟩ := hp
  have hm := landscape_metric h
  rw [← hh.fieldLaw.map_eq] at hb hm
  filter_upwards [hh.update, ae_of_ae_map hh.fieldLaw.aemeasurable hb,
    ae_of_ae_map hh.fieldLaw.aemeasurable hm] with f he hw hf
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact he m
  | succ n hmn ih =>
    have ht : m < n := hmn
    have hx := pin_comp hw hf (earlier n) (past_lt ht) (profile (n+1) f)
    rw [he n] at hx
    exact hx.symm.trans ih

theorem StationaryPast.profile_law (hh : StationaryPast P μ Q) (n : ℕ) :
    HasLaw (profile n) μ Q := by
  have : IsProbabilityMeasure (P.toMeasure.map (clip (-n))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clip _).aemeasurable).mpr inferInstance
  have hj := measurePreserving_snd.hasLaw.comp (hh.joint n)
  exact hj

theorem StationaryPast.layer_law (hh : StationaryPast P μ Q)
    {m n : ℕ} (h : m < n) :
    HasLaw (fun f => (layer f h,profile n f))
      ((P.toMeasure.map (continuumLandscapeSlab (-n) (-m) (past_lt h))).prod μ) Q := by
  let B := continuumLandscapeSlab (-n) (-m) (past_lt h)
  let U (z : WindowState) := (B z.1,z.2)
  have hm : Measurable B := measurable_slab _
  have hu : Measurable U := (hm.comp measurable_fst).prodMk measurable_snd
  have he : HasLaw U ((P.toMeasure.map B).prod μ) (P.toMeasure.prod μ) :=
    (indepFun_prod hm measurable_id).hasLaw_prod
      ((hasLaw_map (P := P.toMeasure) hm.aemeasurable).comp measurePreserving_fst.hasLaw)
      measurePreserving_snd.hasLaw
  have he' := ((hh.joint n).identDistrib (window_law P μ (-n))).comp hu
  have heq : U ∘ window (-n) = U := by
    funext z
    simp only [Function.comp_apply,window,U,B,clip_slab le_rfl]
  rw [heq] at he'
  apply (he'.symm.hasLaw he).congr
  exact .of_forall fun f => Prod.ext (clip_slab le_rfl (past_lt h) (restore f)).symm rfl

end Shocks
end
