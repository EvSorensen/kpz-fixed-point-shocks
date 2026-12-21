import Shocks.Control
import Shocks.Transition

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField}

omit [IsProbabilityMeasure Q] in
theorem same_duration_law (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) {s t : ℝ} (ht : 0 < t) :
    HasLaw (continuumLandscapeSlab s (s+t) (lt_add_of_pos_right s ht) ∘ L)
      (P.toMeasure.map (continuumLandscapeSlab 0 t ht)) Q := by
  refine HasLaw.comp ⟨(measurable_slab _).aemeasurable,?_⟩ hl
  rw [h.1,h.1,scaleSheet_eq,scaleSheet_eq]
  simp only [add_sub_cancel_left,sub_zero]

def movingSheet (L : Ω → LandscapeField) (s : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (ω : Ω) :=
  continuumLandscapeSlab (s n) (s n+t) (lt_add_of_pos_right _ ht) (L ω)

theorem sheet_cutoff (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (s : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ Controlled Q (fun R n ω => ∀ z : ℝ,
      movingSheet L s ht n ω (z,0) - movingSheet L s ht n ω (0,0) + 2*a*z^2 ≤ R) := by
  let a := (1/(2*t))/4
  have ha : 0 < a := by unfold a; positivity
  let B (R : ℝ) := {T : Sheet | ∀ z : ℝ, T (z,0) - T (0,0) + 2*a*z^2 ≤ R}
  have hB (R : ℝ) : MeasurableSet (B R) := by
    apply IsClosed.measurableSet
    simp only [B,ofPred_forall]
    exact isClosed_iInter fun z =>
      isClosed_le (((continuous_eval_const _).sub (continuous_eval_const _)).add
        continuous_const) continuous_const
  have hi := (hasLaw_map (P := P.toMeasure) (measurable_slab ht).aemeasurable).comp hl
  refine ⟨a,ha,controlled_stationary (B := B) (Y := continuumLandscapeSlab 0 t ht ∘ L)
    (fun n => (same_duration_law h hl (s := s n) ht).identDistrib hi)
    hB (fun i j hij T hT z => (hT z).trans hij) ?_⟩
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  rw [← hl.map_eq] at hc
  filter_upwards [ae_of_ae_map hl.aemeasurable hc] with ω hω
  obtain ⟨A,hA⟩ := hω.kernel_upper (s := 0) ht ht 0
  refine ⟨A - continuumLandscapeSlab 0 t ht (L ω) (0,0) + 1/(4*a),fun z => ?_⟩
  have hx := hA z 0 t (by simp) (by simp) (by simp)
  rw [landscapeValue_eq (L ω) ht,show 1/(2*t) = 4*a by unfold a; ring] at hx
  have hy : |z| ≤ a*z^2 + 1/(4*a) := by
    rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (2*a*|z|-1)
    rw [sub_sq,mul_pow,sq_abs] at hs
    linarith
  simp only [Function.comp_apply]
  linarith only [hx,hy,mul_nonneg ha.le (sq_nonneg z)]

theorem centered_upper {A B M : ℝ → ℝ} {d : ℝ}
    (h : ∀ x, M x = max (A x) (d+B x) - max 0 d) (x : ℝ) :
    A x ≤ M x + |d| ∧ B x ≤ M x + |d| := by
  rw [h x]
  have hm : max 0 d ≤ |d| := max_le (abs_nonneg _) (le_abs_self _)
  have hn : max 0 d ≤ d + |d| := max_le (by linarith [neg_le_abs d])
    (le_add_of_nonneg_right (abs_nonneg _))
  constructor
  · linarith only [le_max_left (A x) (d+B x),hm]
  · linarith only [le_max_right (A x) (d+B x),hn]

theorem branch_cutoff {D : ℕ → Ω → ℝ} {M : ℕ → Ω → CFP}
    {A B : ℕ → Ω → ℝ → ℝ} (hd : TightAtInfinity Q D)
    (hs : ∀ n, IdentDistrib (M n) (M 0) Q Q)
    (hmax : ∀ n, ∀ᵐ ω ∂Q, ∀ x, path (M n ω) x =
      max (A n ω x) (D n ω + B n ω x) - max 0 (D n ω))
    {a : ℝ} (ha : 0 < a) :
    Controlled Q (fun R n ω => ∀ x, A n ω x - a*x^2 ≤ R ∧ B n ω x - a*x^2 ≤ R) := by
  have hm := controlled_caps (X := fun n => path ∘ M n)
    (fun n => (hs n).comp continuous_path.measurable)
    (.of_forall fun _ => path_admissible _) ha
  refine hm.combine (controlled_gap hd) (fun R S hR hS =>
    ⟨R+S,by positivity,fun n => ?_⟩)
  filter_upwards [hmax n] with ω hω
  intro h₁ h₂ x
  have h₃ : path (M n ω) x - a*x^2 ≤ R := h₁ x
  obtain ⟨h₄,h₅⟩ := centered_upper hω x
  constructor <;> linarith

end Shocks
end
