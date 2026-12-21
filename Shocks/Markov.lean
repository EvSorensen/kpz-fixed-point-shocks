import Shocks.PastIndependence

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
noncomputable section
namespace Shocks

variable {n : ℕ} {g : (Fin n → CFP) → Fin n → ℝ} {s r t : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField} {F : Ω → Fin n → CFP}

/-- A version of π applied to the common landscape flow, including the initial instant. -/
def projected (g : (Fin n → CFP) → Fin n → ℝ) (s t : ℝ) (L : LandscapeField)
    (p : Fin n → CFP) :=
  if ht : s < t then transition g (continuumLandscapeSlab s t ht L) p else project g p

theorem projected_initial (g : (Fin n → CFP) → Fin n → ℝ)
    (s : ℝ) (L : LandscapeField) (p : Fin n → CFP) :
    projected g s s L p = project g p := by simp [projected]

theorem transition_project (hg : Centering g) {L : LandscapeField} {C : ℝ}
    (hb : GlobalParabolicBound (landscapeValue L) C) (hst : s < t) (p : Fin n → CFP) :
    transition g (continuumLandscapeSlab s t hst L) (project g p) =
      transition g (continuumLandscapeSlab s t hst L) p := by
  let T := continuumLandscapeSlab s t hst L
  let V := fun i => step T (p i)
  have he : (fun i => step T (project g p i)) = fun i => lowerBy (V i) (g p i) := by
    funext i
    apply path_injective
    ext x
    change path (step T (project g p i)) x = path (step T (p i)) x - g p i
    unfold T
    rw [step_eq hb,step_eq hb]
    have hc := landscape_slice_continuous L s
    obtain ⟨⟨y,hy⟩,hY⟩ := (flow_regular hb hc hst (p i)).2.spec x
    obtain ⟨⟨z,hz⟩,hZ⟩ := (flow_regular hb hc hst (project g p i)).2.spec x
    change flow (landscapeValue L) s t (path (project g p i)) x =
      flow (landscapeValue L) s t (path (p i)) x - g p i
    have h₁ := hZ y
    change path (p i) y - g p i + _ ≤ _ at h₁
    change path (p i) z - g p i + _ = _ at hz
    linarith only [hy,hz,hY z,h₁]
  unfold transition
  rw [he]
  exact hg.cancel V p

theorem projected_restart (hg : Centering g) {L : LandscapeField} {C : ℝ}
    (hb : GlobalParabolicBound (landscapeValue L) C) (hm : MetricComposition (landscapeValue L))
    (hsr : s ≤ r) (hrt : r < t) (p : Fin n → CFP) :
    transition g (continuumLandscapeSlab r t hrt L) (projected g s r L p) =
      projected g s t L p := by
  rcases hsr.eq_or_lt with rfl|hsr
  · rw [projected_initial,projected,dite_eq_left hrt]
    exact transition_project hg hb hrt p
  · rw [projected,dite_eq_left hsr,projected,dite_eq_left (hsr.trans hrt)]
    exact transition_comp hg hb hm hsr hrt p

def history (g : (Fin n → CFP) → Fin n → ℝ) (s r : ℝ) (L : Ω → LandscapeField)
    (F : Ω → Fin n → CFP) (ω : Ω) (u : Icc s r) := projected g s u.val (L ω) (F ω)

def readHistory (g : (Fin n → CFP) → Fin n → ℝ) (s r : ℝ)
    (w : (Fin n → CFP) × (Ioc s r × ℚ × ℚ → ℝ)) (u : Icc s r) :=
  if hu : s < u.val then
    transition g (sample_embedding.invFun
      (fun z => w.2 (⟨u.val,hu,u.property.2⟩,z))) w.1
  else project g w.1

theorem measurable_transition_apply {α : Type*} [MeasurableSpace α]
    (hg : Continuous g) {W : α → Sheet} {U : α → Fin n → CFP}
    (hw : Measurable W) (hu : Measurable U) :
    Measurable (fun a => transition g (W a) (U a)) := by
  have h := (measurable_transition hg).comp (hw.prodMk hu)
  exact h

theorem measurable_readHistory (hg : Continuous g) (s r : ℝ) :
    Measurable (readHistory g s r) := by
  apply Measurable.of_eval
  intro u
  by_cases hu : s < u.val
  · simp only [readHistory,dite_eq_left hu]
    apply measurable_transition_apply hg _ measurable_fst
    apply sample_embedding.measurable_invFun.comp
    apply Measurable.of_eval
    intro z
    exact (measurable_pi_apply ((⟨u.val,hu,u.property.2⟩ : Ioc s r),z)).comp
      measurable_snd
  · simp only [readHistory,dite_eq_right hu]
    exact (continuous_project hg).measurable.comp measurable_fst

omit [MeasurableSpace Ω] in
theorem history_factor (g : (Fin n → CFP) → Fin n → ℝ) (s r : ℝ) (L : Ω → LandscapeField)
    (F : Ω → Fin n → CFP) :
    history g s r L F = readHistory g s r ∘ (fun ω => (F ω,recordTo s r (L ω))) := by
  funext ω u
  by_cases hu : s < u.val
  · simp only [history,projected,Function.comp_apply,readHistory,dite_eq_left hu]
    exact congrArg (fun T => transition g T (F ω))
      (sample_embedding.leftInverse_invFun (continuumLandscapeSlab s u.val hu (L ω))).symm
  · simp only [history,projected,Function.comp_apply,readHistory,dite_eq_right hu]

def extend (g : (Fin n → CFP) → Fin n → ℝ) (hsr : s ≤ r)
    (z : (Icc s r → Fin n → CFP) × Sheet) :=
  (z.1, transition g z.2 (z.1 ⟨r,hsr,le_rfl⟩))

theorem measurable_extend (hg : Continuous g) (hsr : s ≤ r) : Measurable (extend g hsr) :=
  measurable_fst.prodMk (measurable_transition_apply hg measurable_snd
    ((measurable_pi_apply (⟨r,hsr,le_rfl⟩ : Icc s r)).comp measurable_fst))

/-- Proposition 2.7(i) expressed as a joint-law identity with the entire
observed history. The next step samples a fresh sheet of duration t-r and
uses only the last state. The initial vector may be random. -/
theorem proposition_2_7_i (hg : Centering g)
    (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L) (hf : Measurable F)
    (hi : IndepFun F (future s ∘ L) Q) (hsr : s ≤ r) (hrt : r < t) :
    HasLaw (fun ω => (history g s r L F ω, projected g s t (L ω) (F ω)))
      (((Q.map (history g s r L F)).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet (t-r) (sub_pos.mpr hrt)))).map
          (extend g hsr)) Q := by
  have hH : Measurable (history g s r L F) := by
    rw [history_factor]
    exact (measurable_readHistory hg.continuous s r).comp
      (hf.prodMk ((measurable_recordTo s r).comp hm))
  have hI : IndepFun (history g s r L F) (continuumLandscapeSlab r t hrt ∘ L) Q := by
    rw [history_factor]
    exact (independent_record h hl hm hf hi hsr hrt).comp
      (measurable_readHistory hg.continuous s r) measurable_id
  have hT : HasLaw (continuumLandscapeSlab r t hrt ∘ L)
      (σ.toMeasure.map (continuumLandscapeScaleSheet (t-r) (sub_pos.mpr hrt))) Q :=
    HasLaw.comp ⟨(measurable_slab hrt).aemeasurable,h.1 r t hrt⟩ hl
  have hw := hI.hasLaw_prod (hasLaw_map hH.aemeasurable) hT
  have hx := (hasLaw_map (P := (Q.map (history g s r L F)).prod
    (σ.toMeasure.map (continuumLandscapeScaleSheet (t-r) (sub_pos.mpr hrt))))
    (measurable_extend hg.continuous hsr).aemeasurable).comp hw
  apply hx.congr
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  have hd := landscape_metric h
  rw [← hl.map_eq] at hc hd
  filter_upwards [ae_of_ae_map hl.aemeasurable hc,ae_of_ae_map hl.aemeasurable hd] with ω hb hD
  exact Prod.ext rfl (projected_restart hg hb hD hsr hrt (F ω)).symm

end Shocks
end
