import Shocks.CutLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Level sampling on a unit interval. A cell receives mass equal
to its height increment, clipped at the right edge of the window. -/

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped ENNReal
noncomputable section
namespace Shocks

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {P : Measure Ω}
  {τ : Ω × ℝ → ℝ} {G : ℝ → Ω → ℝ}

def levelWindow (P : Measure Ω) (τ : Ω × ℝ → ℝ) (c : ℝ≥0∞) :=
  c • (P.prod volume).restrict (τ ⁻¹' Ico 0 1)

theorem levelWindow_nonneg (hτ : Measurable τ) (c : ℝ≥0∞) :
    ∀ᵐ p ∂levelWindow P τ c, 0 ≤ τ p := by
  have hh : ∀ᵐ p ∂(P.prod volume).restrict (τ ⁻¹' Ico 0 1), 0 ≤ τ p :=
    (ae_restrict_mem (hτ measurableSet_Ico)).mono fun p hp => hp.1
  rw [ae_iff,levelWindow,Measure.smul_apply,smul_eq_mul,ae_iff.mp hh,mul_zero]

theorem levelWindow_cell (hτ : Measurable τ)
    (hG : ∀ᵐ ω ∂P, ∀ a t, t ≤ τ (ω,a) ↔ G t ω ≤ a)
    (c : ℝ≥0∞) {s t : ℝ} (hs : 0 ≤ s) {A : Set Ω} (ha : MeasurableSet A) :
    levelWindow P τ c {p | τ p ∈ Ico s t ∧ p.1 ∈ A} =
      c * ∫⁻ ω in A, ENNReal.ofReal (G (min t 1) ω - G (min s 1) ω) ∂P := by
  have hm : MeasurableSet {p : Ω × ℝ | τ p ∈ Ico s t ∧ p.1 ∈ A} :=
    (hτ measurableSet_Ico).inter (measurable_fst ha)
  rw [levelWindow,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm,
    Measure.prod_apply (hm.inter (hτ measurableSet_Ico)),← lintegral_indicator ha]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hG] with ω hw
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h,← Real.volume_Ico]
    congr 1
    ext a
    simp only [mem_preimage,mem_inter_iff,mem_Ico,mem_ofPred_eq,h,and_true]
    rw [← hw,lt_iff_not_ge (a := a),← hw,not_le]
    grind
  rw [indicator_of_notMem h]
  simp [h]

theorem independent_weight [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    {f : E → ℝ≥0∞} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y P) (hf : Measurable f) {B : Set F} (hb : MeasurableSet B) :
    (∫⁻ ω in Y ⁻¹' B, f (X ω) ∂P) = (∫⁻ ω, f (X ω) ∂P) * P (Y ⁻¹' B) := by
  let H := fun p : E × F => (Prod.snd ⁻¹' B).indicator (fun z => f z.1) p
  have hm : Measurable H := (hf.comp measurable_fst).indicator (measurable_snd hb)
  have he : (∫⁻ ω in Y ⁻¹' B, f (X ω) ∂P) =
      ∫⁻ p, H p ∂P.map (fun ω => (X ω,Y ω)) := by
    rw [← lintegral_indicator (hy hb),lintegral_map hm (hx.prodMk hy)]
    rfl
  rw [he,hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    lintegral_prod _ hm.aemeasurable,← lintegral_map hf hx,← lintegral_mul_const _ hf]
  apply lintegral_congr
  intro x
  rw [← Measure.map_apply hy hb,← setLIntegral_const,← lintegral_indicator hb]
  rfl

theorem levelWindow_factor [IsProbabilityMeasure P] (hτ : Measurable τ)
    (hG : ∀ᵐ ω ∂P, ∀ a t, t ≤ τ (ω,a) ↔ G t ω ≤ a)
    (c : ℝ≥0∞) {ν : Measure F} {X : ℝ → Ω → E} {Y : ℝ → Ω → F}
    (hx : ∀ t, Measurable (X t)) (hy : ∀ t, Measurable (Y t))
    (hg : ∀ t, Measurable (G t)) (hl : ∀ t, HasLaw (Y t) ν P)
    (hi : ∀ s u t, s ≤ u → u ≤ t →
      IndepFun (fun ω => (X t ω,G u ω - G s ω)) (Y t) P) :
    CellFactor (levelWindow P τ c) ν τ (fun t p => X t p.1) (fun t p => Y t p.1) := by
  intro s t hs hst A ha B hb
  let U := fun ω => (X t ω,G (min t 1) ω - G (min s 1) ω)
  let f := (Prod.fst ⁻¹' A).indicator (fun z : E × ℝ => ENNReal.ofReal z.2)
  have hu : Measurable U := (hx t).prodMk ((hg _).sub (hg _))
  have hf : Measurable f := measurable_snd.ennreal_ofReal.indicator (measurable_fst ha)
  have hi' : IndepFun U (Y t) P := hi _ _ _ (min_le_min_right 1 hst.le) (min_le_left _ _)
  have hw := independent_weight hu (hy t) hi' hf hb
  have he : (fun ω => f (U ω)) = (X t ⁻¹' A).indicator
      (fun ω => ENNReal.ofReal (G (min t 1) ω - G (min s 1) ω)) := rfl
  rw [he,lintegral_indicator ((hx t) ha),lintegral_indicator ((hx t) ha),
    Measure.restrict_restrict ((hx t) ha),← Measure.map_apply (hy t) hb,(hl t).map_eq] at hw
  have hA := (hx t) ha
  have hB := (hy t) hb
  change levelWindow P τ c {p | τ p ∈ Ico s t ∧ p.1 ∈ (X t ⁻¹' A ∩ Y t ⁻¹' B)} =
    levelWindow P τ c {p | τ p ∈ Ico s t ∧ p.1 ∈ X t ⁻¹' A} * ν B
  rw [levelWindow_cell hτ hG c hs (hA.inter hB),levelWindow_cell hτ hG c hs hA,hw,mul_assoc]

/-- Sample levels with Lebesgue measure over crossings in the unit window.
The future mark has its original law and is independent of the past mark. -/
theorem levelWindow_product [IsProbabilityMeasure P] (hτ : Measurable τ)
    (hG : ∀ᵐ ω ∂P, ∀ a t, t ≤ τ (ω,a) ↔ G t ω ≤ a)
    (c : ℝ≥0∞) [IsProbabilityMeasure (levelWindow P τ c)]
    [TopologicalSpace E] [TopologicalSpace F]
    [BorelSpace (E × F)] [HasOuterApproxClosed (E × F)]
    {ν : Measure F} [IsProbabilityMeasure ν] {X : ℝ → Ω → E} {Y : ℝ → Ω → F}
    (hx : Measurable (uncurry X)) (hy : Measurable (uncurry Y))
    (cx : ∀ ω, Continuous fun t => X t ω) (cy : ∀ ω, Continuous fun t => Y t ω)
    (hg : ∀ t, Measurable (G t)) (hl : ∀ t, HasLaw (Y t) ν P)
    (hi : ∀ s u t, s ≤ u → u ≤ t →
      IndepFun (fun ω => (X t ω,G u ω - G s ω)) (Y t) P) :
    (levelWindow P τ c).map (fun p => (X (τ p) p.1,Y (τ p) p.1)) =
      ((levelWindow P τ c).map (fun p => X (τ p) p.1)).prod ν := by
  have hh := levelWindow_factor hτ hG c (fun t => hx.comp (measurable_const (a := t) |>.prodMk
    measurable_id)) (fun t => hy.comp (measurable_const (a := t) |>.prodMk measurable_id)) hg hl hi
  exact hh.at_cut hτ (levelWindow_nonneg hτ c)
    (hx.comp (measurable_fst.prodMk measurable_snd.fst))
    (hy.comp (measurable_fst.prodMk measurable_snd.fst)) (fun p => cx p.1) (fun p => cy p.1)

end Shocks
end
