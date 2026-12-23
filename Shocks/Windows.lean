import Shocks.Exclusion
import StationaryHorizon.Flip

open MeasureTheory ProbabilityTheory Set Filter PathLaws.DL PathLaws.DL.Draft StationaryHorizon
noncomputable section
namespace Shocks

local instance : LocallyCompactSpace LandscapeDomain :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

/-- A retraction onto the domain with both times after the cut.
Translate both time coordinates by the same nonnegative amount. -/
def clipPoint (s : ℝ) : C(LandscapeDomain,LandscapeDomain) :=
  ⟨fun p => continuumMetricPoint (p.val 0) (p.val 1) (max s (p.val 2))
    (max s (p.val 2) + (p.val 3 - p.val 2)) (lt_add_of_pos_right _ (sub_pos.mpr p.property)), by
    unfold continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    have he (i : Fin 4) : Continuous (fun p : LandscapeDomain => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    fin_cases j
    · exact he 0
    · exact he 1
    · exact continuous_const.max (he 2)
    · exact (continuous_const.max (he 2)).add ((he 3).sub (he 2))⟩

theorem clipPoint_time (s : ℝ) (p : LandscapeDomain) : s ≤ (clipPoint s p).val 2 :=
  le_max_left _ _

theorem clipPoint_eq {s : ℝ} (p : LandscapeDomain) (h : s ≤ p.val 2) : clipPoint s p = p := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [clipPoint,continuumMetricPoint,max_eq_right h]

def clip (s : ℝ) (g : LandscapeField) := g.comp (clipPoint s)

theorem measurable_clip (s : ℝ) : Measurable (clip s) :=
  ContinuousMap.measurable_iff_eval.mpr fun p => ContinuousMap.measurable_eval (clipPoint s p)

theorem clip_clip {s t : ℝ} (h : s ≤ t) (g : LandscapeField) : clip t (clip s g) = clip t g :=
  ContinuousMap.ext fun p => congrArg g (clipPoint_eq _ (h.trans (clipPoint_time _ p)))

theorem clip_slab {s t r : ℝ} (h : r ≤ s) (ht : s < t) (g : LandscapeField) :
    continuumLandscapeSlab s t ht (clip r g) = continuumLandscapeSlab s t ht g :=
  ContinuousMap.ext fun p => congrArg g (clipPoint_eq (continuumMetricPoint p.1 p.2 s t ht) h)

def clipSequence (g : LandscapeField) (n : ℕ) := clip (-n) g

theorem clipSequence_embedding : MeasurableEmbedding clipSequence := by
  apply (Measurable.of_eval (fun n : ℕ => measurable_clip (-n))).measurableEmbedding
  intro g k he
  apply ContinuousMap.ext
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt (-p.val 2)
  have hx := ContinuousMap.congr_fun (congrFun he n) p
  change g (clipPoint (-n) p) = k (clipPoint (-n) p) at hx
  rwa [clipPoint_eq p (by linarith : -(n:ℝ) ≤ p.val 2)] at hx

variable {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {μ : Measure CFP} [IsProbabilityMeasure μ]

theorem cut_independent (h : IsContinuumLandscapeLaw σ P)
    {s t : ℝ} (ht : s < t) :
    IndepFun (continuumLandscapeSlab s t ht) (clip t) P.toMeasure := by
  let : Nonempty LandscapeDomain := ⟨continuumMetricPoint 0 0 0 1 one_pos⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq LandscapeDomain
  let sample (g : LandscapeField) (n : ℕ) := g (u n)
  have he : MeasurableEmbedding sample := by
    have hc : Continuous sample := continuous_pi fun n => continuous_eval_const (u n)
    apply hc.measurableEmbedding
    intro g k hk
    exact ContinuousMap.ext (congrFun (hu.equalizer g.continuous k.continuous hk))
  let A (i : ℚ × ℚ) : Domain := continuumMetricPoint i.1 i.2 s t ht
  have hi : IndepFun (sampleSheet ∘ continuumLandscapeSlab s t ht)
      (sample ∘ clip t) P.toMeasure :=
    independent_time_cut h t A (fun i => clipPoint t (u i)) (fun _ => le_rfl)
      (fun i => clipPoint_time t (u i))
  have hj := hi.comp sample_embedding.measurable_invFun he.measurable_invFun
  have e₁ : sample_embedding.invFun ∘ (sampleSheet ∘ continuumLandscapeSlab s t ht) =
      continuumLandscapeSlab s t ht := funext fun _ => sample_embedding.leftInverse_invFun _
  have e₂ : he.invFun ∘ (sample ∘ clip t) = clip t := funext fun _ => he.leftInverse_invFun _
  rwa [e₁,e₂] at hj

abbrev WindowState := LandscapeField × CFP

def window (s : ℝ) (z : WindowState) : WindowState := (clip s z.1,z.2)

theorem measurable_window (s : ℝ) : Measurable (window s) :=
  ((measurable_clip s).comp measurable_fst).prodMk measurable_snd

def advance {s t : ℝ} (ht : s < t) (z : WindowState) : WindowState :=
  (clip t z.1, pin (step (continuumLandscapeSlab s t ht z.1) z.2))

theorem measurable_advance {s t : ℝ} (ht : s < t) : Measurable (advance ht) := by
  have hm := measurable_step.comp (((measurable_slab ht).comp
    (show Measurable (fun z : WindowState => z.1) from measurable_fst)).prodMk measurable_snd)
  exact ((measurable_clip t).comp measurable_fst).prodMk (continuous_pin.measurable.comp hm)

theorem advance_window {s t : ℝ} (ht : s < t) :
    advance ht ∘ window s = advance ht := by
  funext z
  simp only [Function.comp_apply,window,advance,clip_clip ht.le,clip_slab le_rfl]

theorem window_law (P : ProbabilityMeasure LandscapeField) (μ : Measure CFP)
    [IsProbabilityMeasure μ] (s : ℝ) :
    HasLaw (window s) ((P.toMeasure.map (clip s)).prod μ) (P.toMeasure.prod μ) :=
  (indepFun_prod (measurable_clip s) measurable_id).hasLaw_prod
    ((hasLaw_map (P := P.toMeasure) (measurable_clip s).aemeasurable).comp
      measurePreserving_fst.hasLaw) measurePreserving_snd.hasLaw

theorem pinned_slab_law (h : IsContinuumLandscapeLaw σ P) (hi : InvariantPinned P μ)
    {s t : ℝ} (ht : s < t) :
    HasLaw (fun z : CFP × Sheet => pin (step z.2 z.1)) μ
      (μ.prod (P.toMeasure.map (continuumLandscapeSlab s t ht))) := by
  let U (z : CFP × Sheet) := pin (step z.2 z.1)
  have hu : Measurable U := continuous_pin.measurable.comp (measurable_step.comp measurable_swap)
  have hd : 0 < t-s := sub_pos.mpr ht
  have he : P.toMeasure.map (continuumLandscapeSlab s t ht) =
      P.toMeasure.map (continuumLandscapeSlab 0 (t-s) hd) := by
    rw [h.1,h.1,scaleSheet_eq,scaleSheet_eq,sub_zero]
  rw [he]
  have hw : HasLaw (fun z : WindowState => (z.2,continuumLandscapeSlab 0 (t-s) hd z.1))
      (μ.prod (P.toMeasure.map (continuumLandscapeSlab 0 (t-s) hd))) (P.toMeasure.prod μ) :=
    (indepFun_prod (measurable_slab hd) measurable_id).symm.hasLaw_prod
      measurePreserving_snd.hasLaw
      ((hasLaw_map (P := P.toMeasure) (measurable_slab hd).aemeasurable).comp
        measurePreserving_fst.hasLaw)
  have hx := (hasLaw_map (P := μ.prod (P.toMeasure.map (continuumLandscapeSlab 0 (t-s) hd)))
    hu.aemeasurable).comp hw
  exact ⟨hu.aemeasurable,hx.map_eq.symm.trans (hi _ hd).map_eq⟩

theorem advance_law (h : IsContinuumLandscapeLaw σ P) (hi : InvariantPinned P μ)
    {s t : ℝ} (ht : s < t) :
    MeasurePreserving (advance ht) ((P.toMeasure.map (clip s)).prod μ)
      ((P.toMeasure.map (clip t)).prod μ) := by
  let Q := P.toMeasure.prod μ
  let A := continuumLandscapeSlab s t ht
  have hm : Measurable A := measurable_slab ht
  have hl : HasLaw Prod.fst P.toMeasure Q := measurePreserving_fst.hasLaw
  have hz : HasLaw Prod.snd μ Q := measurePreserving_snd.hasLaw
  have hA := (hasLaw_map (P := P.toMeasure) hm.aemeasurable).comp hl
  have hB := (hasLaw_map (P := P.toMeasure) (measurable_clip t).aemeasurable).comp hl
  have hj : IndepFun (fun z : WindowState => (z.2,A z.1)) (clip t ∘ Prod.fst) Q :=
    join_independent measurable_snd (hm.comp measurable_fst) ((measurable_clip t).comp measurable_fst)
      (indepFun_prod (hm.prodMk (measurable_clip t)) measurable_id).symm
      (pull_independent hl hm (measurable_clip t) (cut_independent h ht))
  let U (z : CFP × Sheet) := pin (step z.2 z.1)
  have hu : Measurable U := continuous_pin.measurable.comp (measurable_step.comp measurable_swap)
  have hw := (indepFun_prod hm measurable_id).symm.hasLaw_prod hz hA
  have hx := (hj.symm.comp measurable_id hu).hasLaw_prod hB ((pinned_slab_law h hi ht).comp hw)
  refine ⟨measurable_advance ht,?_⟩
  rw [← (window_law P μ s).map_eq,Measure.map_map (measurable_advance ht) (measurable_window s),
    advance_window]
  exact hx.map_eq

end Shocks
end
