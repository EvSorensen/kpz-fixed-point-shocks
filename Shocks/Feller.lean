import Shocks.Borel
import StationaryHorizon.LandscapeBound
import StationaryHorizon.VariationalMeasurability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint measurability and the Feller property for common landscape evolution. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

theorem measurable_score_sup {s t : ℝ} (hst : s < t) (x : ℝ) :
    Measurable (fun z : LandscapeField × CFP =>
      sSup (range (fun y => path z.2 y + landscapeValue z.1 y s x t))) := by
  refine measurable_variational_value (F := fun z : LandscapeField × CFP =>
    fun y => path z.2 y + landscapeValue z.1 y s x t) (fun y => ?_)
  simp only [landscapeValue,dite_eq_left hst]
  exact ((continuous_eval_const y).comp (continuous_path.comp continuous_snd)).add
    ((continuous_eval_const _).comp continuous_fst)

theorem flow_eq_score_sup {L : Field} {f : ℝ → ℝ} {s t : ℝ}
    (hm : Maximizes L s t f) (x : ℝ) :
    flow L s t f x = sSup (range fun y => f y + L y s x t) := by
  obtain ⟨⟨y,hy⟩,hb⟩ := hm.spec x
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨y,hy⟩,by rintro _ ⟨w,rfl⟩; exact hb w⟩

/-- A single null set suffices for every initial profile. On this null set
use the identity so the map remains continuous in its initial data. -/
theorem measurable_evolution {P : Measure LandscapeField}
    (hb : ∀ᵐ g ∂P, ∃ C, GlobalParabolicBound (landscapeValue g) C)
    {s t : ℝ} (hst : s < t) :
    ∃ H : LandscapeField → CFP → CFP, Measurable (Function.uncurry H) ∧
      (∀ g, Continuous (H g)) ∧ ∀ᵐ g ∂P, ∀ p x,
        path (H g p) x = flow (landscapeValue g) s t (path p) x := by
  classical
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hb)
  have hreg (g : LandscapeField) (hg : g ∉ N) :
      ∃ C, GlobalParabolicBound (landscapeValue g) C := by
    by_contra he
    exact hg (hN he)
  let H (g : LandscapeField) (p : CFP) :=
    if hg : g ∉ N then
      evolveProfile (hreg g hg).choose_spec (landscape_slice_continuous g s) hst p
    else p
  refine ⟨H,measurable_iff_eval.mpr ?_,?_,?_⟩
  · intro x
    let F (z : LandscapeField × CFP) :=
      sSup (range (fun y => path z.2 y + landscapeValue z.1 y s x t))
    let A := {z : LandscapeField × CFP | z.1 ∈ N}
    have hA : MeasurableSet A := measurable_fst hm
    have hmF : Measurable F := measurable_score_sup hst x
    have he : (fun z : LandscapeField × CFP => path (H z.1 z.2) x) =
        A.piecewise (fun z => path z.2 x) F := by
      funext z
      by_cases h : z.1 ∈ N
      · rw [A.piecewise_eq_of_mem _ _ (show z ∈ A from h)]
        simp [H,h]
      · rw [A.piecewise_eq_of_notMem _ _ (show z ∉ A from h)]
        simp only [H,dite_eq_left h]
        exact flow_eq_score_sup (flow_regular (hreg z.1 h).choose_spec
          (landscape_slice_continuous z.1 s) hst z.2).2 x
    change Measurable (fun z : LandscapeField × CFP => path (H z.1 z.2) x)
    rw [he]
    exact Measurable.piecewise hA ((continuous_eval_const x).comp
      (continuous_path.comp continuous_snd)).measurable hmF
  · intro g
    by_cases hg : g ∈ N
    · simp only [H,dite_eq_right (not_not.mpr hg)]
      exact continuous_id
    · simp only [H,dite_eq_left hg]
      exact continuous_evolveProfile _ _ _
  · filter_upwards [show ∀ᵐ g ∂P, g ∉ N from ae_iff.mpr (by simpa using hn)] with g hg p x
    simp only [H,dite_eq_left hg]
    rfl

/-- Feller continuity for a common random evolution followed by a continuous
observation. The input space can also be a finite product of profiles. -/
theorem continuous_average {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [TopologicalSpace E] [FirstCountableTopology E]
    {F : Ω → E → ℝ} (hm : ∀ p, Measurable (fun ω => F ω p))
    (hc : ∀ ω, Continuous (F ω)) {B : ℝ} (hb : ∀ ω p, ‖F ω p‖ ≤ B) :
    Continuous (fun p => ∫ ω, F ω p ∂P) := by
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hm (u n)).aestronglyMeasurable) (integrable_const B)
    (fun n => .of_forall fun ω => hb ω (u n))
    (.of_forall fun ω => ((hc ω).tendsto p).comp hu)

theorem feller {P : Measure LandscapeField} [IsFiniteMeasure P]
    {H : LandscapeField → CFP → CFP} (hm : Measurable (Function.uncurry H))
    (hc : ∀ g, Continuous (H g)) {φ : CFP → ℝ} (hφ : Continuous φ)
    {B : ℝ} (hb : ∀ p, ‖φ p‖ ≤ B) :
    Continuous (fun p => ∫ g, φ (H g p) ∂P) := by
  exact continuous_average (P := P) (F := fun g p => φ (H g p))
    (fun p => hφ.measurable.comp (hm.comp (measurable_id.prodMk measurable_const)))
    (fun g => hφ.comp (hc g)) (fun g p => hb _)

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

def lowerBy (p : CFP) (c : ℝ) : CFP :=
  pack ⟨fun x => path p x - c, (path p).continuous.sub continuous_const⟩ (by
    intro a ha
    obtain ⟨B,hB⟩ := path_admissible p a ha
    refine ⟨B-c,fun x => ?_⟩
    change path p x - c - a*x^2 ≤ B-c
    linarith [hB x])

theorem cap_lowerBy (p : CFP) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    cap (path (lowerBy p c)) a = cap (path p) a - c := by
  apply le_antisymm
  · apply cap_le
    intro x
    change path p x - c - a*x^2 ≤ _
    linarith [(path_admissible p).le_cap ha x]
  · apply sub_le_iff_le_add.mpr
    apply cap_le
    intro x
    have h := (path_admissible (lowerBy p c)).le_cap ha x
    change path p x - c - a*x^2 ≤ _ at h
    linarith

theorem continuous_lowerBy : Continuous (Function.uncurry lowerBy) := by
  have hc : Continuous (fun z : CFP × ℝ => path (lowerBy z.1 z.2)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_eval.comp
      ((continuous_path.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).sub
        (continuous_snd.comp continuous_fst)
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  refine tendsto_iff_caps.mpr ⟨(hc.tendsto p).comp hu,fun a ha => ?_⟩
  have ht := (tendsto_iff_caps.mp ((continuous_fst.tendsto p).comp hu)).2 a ha
  simp only [Function.comp_apply,Function.uncurry,cap_lowerBy _ _ ha]
  exact ht.sub ((continuous_snd.tendsto p).comp hu)

variable {n : ℕ}

def project (g : (Fin n → CFP) → Fin n → ℝ) (f : Fin n → CFP) (i : Fin n) :=
  lowerBy (f i) (g f i)

theorem continuous_project {g : (Fin n → CFP) → Fin n → ℝ} (hg : Continuous g) :
    Continuous (project g) :=
  continuous_pi fun i => continuous_lowerBy.comp
    ((continuous_apply i).prodMk ((continuous_apply i).comp hg))

theorem directed_evolution {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P)
    {s t : ℝ} (hst : s ≤ t) :
    ∃ H : LandscapeField → CFP → CFP, Measurable (Function.uncurry H) ∧
      (∀ g, Continuous (H g)) ∧ ∀ᵐ g ∂P.toMeasure, ∀ p x,
        path (H g p) x = if s = t then path p x else flow (landscapeValue g) s t (path p) x := by
  rcases hst.eq_or_lt with rfl|hlt
  · exact ⟨fun _ p => p,measurable_snd,fun _ => continuous_id,
      .of_forall fun _ _ _ => by simp⟩
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  simpa only [ite_eq_right hlt.ne] using
    measurable_evolution (P := P.toMeasure) (hc.mono fun g h => ⟨C g,h⟩) hlt

/-- Proposition 2.7(ii). All coordinates use the same landscape. The Feller
statement alone works for any continuous centering, including nonlinear ones. -/
theorem proposition_2_7_ii {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) {t : ℝ} (ht : 0 ≤ t)
    {g : (Fin n → CFP) → Fin n → ℝ} (hg : Continuous g) :
    ∃ H : LandscapeField → CFP → CFP, Measurable (Function.uncurry H) ∧
      (∀ᵐ L ∂P.toMeasure, ∀ p x, path (H L p) x =
        if 0 = t then path p x else flow (landscapeValue L) 0 t (path p) x) ∧
      ∀ φ : (Fin n → CFP) → ℝ, Continuous φ → (∃ B, ∀ f, ‖φ f‖ ≤ B) →
        Continuous (fun f : Fin n → CFP =>
          ∫ L, φ (project g (fun i => H L (f i))) ∂P.toMeasure) := by
  obtain ⟨H,hm,hc,he⟩ := directed_evolution hp ht
  refine ⟨H,hm,he,?_⟩
  rintro φ hφ ⟨B,hB⟩
  apply continuous_average (P := P.toMeasure)
    (F := fun L (f : Fin n → CFP) => φ (project g (fun i => H L (f i)))) (B := B)
  · intro f
    exact (hφ.comp (continuous_project hg)).measurable.comp
      (Measurable.of_eval fun i => hm.comp (measurable_id.prodMk measurable_const))
  · intro L
    exact (hφ.comp (continuous_project hg)).comp
      (continuous_pi fun i => (hc L).comp (continuous_apply i))
  · exact fun _ _ => hB _

end Shocks
end
