import Shocks.FlatLimit

/-! An explicit CDF formula for the remaining one-point law. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

open PathLaws.BrownianBridgeGibbs

def belowParabola (b : ℝ) := {f : C(ℝ,ℝ) | ∀ x, f x ≤ b + x^2}

theorem closed_belowParabola (b : ℝ) : IsClosed (belowParabola b) := by
  simp only [belowParabola,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (continuous_eval_const _) continuous_const

theorem reverse_belowParabola (b : ℝ) :
    reversePath ⁻¹' belowParabola b = belowParabola b := by
  ext f
  constructor
  · intro h x
    have hx : f (- -x) ≤ b + (-x)^2 := h (-x)
    simpa only [neg_neg,neg_sq] using hx
  · intro h x
    change f (-x) ≤ _
    simpa only [neg_sq] using h (-x)

variable {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}

theorem flat_cdf (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P) (b : ℝ) :
    flatLaw σ (Iic b) = sectionLaw σ (belowParabola b) := by
  have hm : Measurable (fun T => path (flat T) 0) :=
    ((continuous_eval_const 0).comp continuous_path).measurable.comp measurable_flat
  have hu := unit_slab h
  rw [flatLaw,sectionLaw,← hu.map_eq,Measure.map_apply hm measurableSet_Iic,
    Measure.map_apply measurable_sectionPath (closed_belowParabola b).measurableSet,
    Measure.map_apply (measurable_slab one_pos) (hm measurableSet_Iic),
    Measure.map_apply (measurable_slab one_pos)
      (measurable_sectionPath (closed_belowParabola b).measurableSet)]
  apply measure_congr
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  filter_upwards [hc] with g hg
  apply propext
  let T := continuumLandscapeSlab 0 1 one_pos g
  let p := constantProfile 0
  change path (step (continuumLandscapeSlab 0 1 one_pos g) p) 0 ≤ b ↔
    ∀ x : ℝ, T (x,0)+x^2 ≤ b+x^2
  rw [step_eq hg one_pos]
  change flow (landscapeValue g) 0 1 (path p) 0 ≤ b ↔ _
  obtain ⟨⟨x,hx⟩,hb⟩ := (flow_regular hg (landscape_slice_continuous g 0) one_pos p).2.spec 0
  have he (y) : path p y + landscapeValue g y 0 0 1 = T (y,0) := by
    rw [landscapeValue_eq g one_pos,show path p y = 0 from rfl,zero_add]
  constructor
  · intro hl y
    exact add_le_add_left ((he y).symm.trans_le ((hb y).trans hl)) _
  · intro ha
    rw [← hx,he]
    exact le_of_add_le_add_right (ha x)

def grid (d : ℕ → ℝ) (n : ℕ) := (Finset.range n).image d

def gridSeries (d : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℝ :=
  let t := (grid d n).orderEmbOfFin rfl
  physicalAiryGapSeries t (fun i => b+(t i)^2) b

theorem grid_event_eq (d : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    let t := (grid d n).orderEmbOfFin rfl
    {f : C(ℝ,ℝ) | ∀ x ∈ grid d n, f x ≤ b + x^2} =
      {f | ∀ i, f (t i) ≤ b + (t i)^2} := by
  intro t
  ext f
  constructor
  · exact fun h i => h _ ((grid d n).orderEmbOfFin_mem rfl i)
  · intro h x hx
    have hx' : x ∈ range t := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i,rfl⟩ := hx'
    exact h i

theorem grid_cdf {R : ProbabilityMeasure LineEnsemble}
    (hr : IsParabolicAiryLineEnsembleLaw R) (d : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    (R.map airySheet_actualTopRow).toMeasure.real
      {f | ∀ x ∈ grid d n, f x ≤ b + x^2} = gridSeries d b n := by
  obtain ⟨Q,hpad,hQ⟩ := hr
  let t := (grid d n).orderEmbOfFin rfl
  have he := grid_event_eq d b n
  rw [he]
  exact airy_actualTopRow_upper_cdf Q hpad R hQ t (fun i => b+(t i)^2)
    t.strictMono b (fun i => le_add_of_nonneg_right (sq_nonneg _))

theorem grid_probability_limit (μ : Measure C(ℝ,ℝ)) [IsFiniteMeasure μ]
    {d : ℕ → ℝ} (hd : DenseRange d) (b : ℝ) :
    Tendsto (fun n => μ.real {f | ∀ x ∈ grid d n, f x ≤ b+x^2})
      atTop (𝓝 (μ.real (belowParabola b))) := by
  let S := fun n => {f : C(ℝ,ℝ) | ∀ x ∈ grid d n, f x ≤ b+x^2}
  have hm (n : ℕ) : NullMeasurableSet (S n) μ := by
    have hc : IsClosed (S n) := by
      simp only [S,ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (continuous_eval_const _) continuous_const
    exact hc.measurableSet.nullMeasurableSet
  have ha : Antitone S := fun _ _ hij _ hj x hx =>
    hj x (Finset.image_mono d (Finset.range_mono hij) hx)
  have hi : (⋂ n, S n) = belowParabola b := by
    ext f
    constructor
    · intro hf x
      have hc : IsClosed {x : ℝ | f x ≤ b+x^2} :=
        isClosed_le f.continuous (by fun_prop)
      have ht : range d ⊆ {x : ℝ | f x ≤ b+x^2} := by
        rintro _ ⟨i,rfl⟩
        exact mem_iInter.mp hf (i+1) _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
          (Nat.lt_succ_self _),rfl⟩)
      exact closure_minimal ht hc (hd x)
    · exact fun hf => mem_iInter.mpr fun _ x _ => hf x
  have ht := tendsto_measure_iInter_atTop hm ha ⟨0,measure_ne_top _ _⟩
  rw [hi] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

/-- Any increasing exhaustion of a countable dense set of times gives the
same CDF. Each finite stage is a Fredholm series at explicit thresholds. -/
theorem grid_limit (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    {d : ℕ → ℝ} (hd : DenseRange d) (b : ℝ) :
    Tendsto (gridSeries d b) atTop (𝓝 ((flatLaw σ).real (Iic b))) := by
  obtain ⟨R,hr,he⟩ := section_topRow hσ
  let μ := (R.map airySheet_actualTopRow).toMeasure
  rw [measureReal_def,flat_cdf hσ h,he,Measure.map_apply measurable_reversePath
    (closed_belowParabola b).measurableSet,reverse_belowParabola]
  apply (grid_probability_limit μ hd b).congr
  exact fun n => grid_cdf hr d b n

end Shocks
end
