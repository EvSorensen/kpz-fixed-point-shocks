import Shocks.SectionMixing

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

variable {μ : Measure C(ℝ,ℝ)} [IsProbabilityMeasure μ]

theorem translatePath_add (s t : ℝ) (f : C(ℝ,ℝ)) :
    translatePath s (translatePath t f) = translatePath (s+t) f := by
  ext x
  simp [translatePath,add_assoc]

theorem continuous_translatePath :
    Continuous (fun z : ℝ × C(ℝ,ℝ) => translatePath z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_fst.comp continuous_fst)))

/-- Translate a compact family of paths by a sufficiently small amount and
all paths remain in the given open neighborhood. -/
theorem translates_near {K U : Set C(ℝ,ℝ)} (hk : IsCompact K) (hu : IsOpen U)
    (h : K ⊆ U) : ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → ∀ f ∈ K, translatePath t f ∈ U := by
  have he : ({0} : Set ℝ) ×ˢ K ⊆ (fun z : ℝ × C(ℝ,ℝ) => translatePath z.1 z.2) ⁻¹' U := by
    rintro ⟨s,f⟩ ⟨hs,hf⟩
    change s = 0 at hs
    change translatePath s f ∈ U
    rw [hs,show translatePath 0 f = f by ext x; simp [translatePath]]
    exact h hf
  obtain ⟨u,v,ho,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hk
    (hu.preimage continuous_translatePath) he
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (h₁ (mem_singleton _)))
  refine ⟨δ,hδ,fun t ht f hf => h₃ (show (t,f) ∈ u ×ˢ v from ⟨hd ?_,h₂ hf⟩)⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht

theorem correlation_uniform (hs : ∀ s, MeasurePreserving (translatePath s) μ μ)
    {A B : Set C(ℝ,ℝ)} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r s : ℝ, |r-s| < δ →
      |μ.real (A ∩ translatePath r ⁻¹' B) - μ.real (A ∩ translatePath s ⁻¹' B)| < ε := by
  have he : 0 < ε/2 := by positivity
  obtain ⟨K,hk,hc,h₁⟩ := hB.exists_isCompact_sdiff_lt (measure_ne_top μ B)
    (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨U,hu,ho,_,h₂⟩ := hB.exists_isOpen_sdiff_lt (measure_ne_top μ B)
    (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨δ,hδ,hd⟩ := translates_near hc ho (hk.trans hu)
  have hsmall {D : Set C(ℝ,ℝ)} (h : μ D < ENNReal.ofReal (ε/2)) : μ.real D < ε/2 := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal he.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h
  have h (r s : ℝ) (ht : |s-r| < δ) :
      μ.real (A ∩ translatePath r ⁻¹' B) < μ.real (A ∩ translatePath s ⁻¹' B) + ε := by
    have hh : A ∩ translatePath r ⁻¹' B ⊆ (A ∩ translatePath s ⁻¹' B) ∪
        (translatePath r ⁻¹' (B \ K) ∪ translatePath s ⁻¹' (U \ B)) := by
      rintro f ⟨ha,hb⟩
      by_cases hy : translatePath r f ∈ K
      · have hv := hd (s-r) ht (translatePath r f) hy
        rw [translatePath_add,sub_add_cancel] at hv
        by_cases hx : translatePath s f ∈ B
        · exact Or.inl ⟨ha,hx⟩
        · exact Or.inr (Or.inr ⟨hv,hx⟩)
      · exact Or.inr (Or.inl ⟨hb,hy⟩)
    refine (measureReal_mono hh).trans_lt ((measureReal_union_le _ _).trans_lt
      (add_lt_add_right ?_ _))
    apply (measureReal_union_le _ _).trans_lt
    rw [(hs r).measureReal_preimage (hB.diff hc.measurableSet).nullMeasurableSet,
        (hs s).measureReal_preimage (ho.measurableSet.diff hB).nullMeasurableSet]
    linarith only [hsmall h₁,hsmall h₂]
  refine ⟨δ,hδ,fun r s ht => abs_lt.mpr ?_⟩
  have hv := h s r ht
  rw [abs_sub_comm] at ht
  constructor <;> linarith only [hv,h r s ht]


theorem tendsto_real_of_unit_translates {F : ℝ → ℝ} {c : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r s : ℝ, |r-s| < δ → |F r - F s| < ε)
    (ht : ∀ s : ℝ, Tendsto (fun n : ℕ => F (s+n)) atTop (𝓝 c)) :
    Tendsto F atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hc _ (half_pos hε)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_finite_subcover
    (fun x => Metric.ball x δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self hδ⟩)
  have h : ∀ᶠ n : ℕ in atTop, ∀ s ∈ D, dist (F (s+n)) c < ε/2 :=
    D.eventually_all.mpr fun s _ => Metric.tendsto_nhds.mp (ht s) _ (half_pos hε)
  filter_upwards [tendsto_nat_floor_atTop.eventually h,eventually_ge_atTop (0:ℝ)] with x hx hx'
  have hf : x - (⌊x⌋₊:ℝ) ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le hx'),
    by linarith [Nat.lt_floor_add_one x]⟩
  obtain ⟨s,hs,hw⟩ := mem_iUnion₂.mp (hD hf)
  rw [Metric.mem_ball,Real.dist_eq,sub_right_comm,sub_sub] at hw
  have he : dist (F x) (F (s+⌊x⌋₊)) < ε/2 := by
    rw [Real.dist_eq]
    exact hd _ _ hw
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add he (hx s hs)).trans_eq (add_halves ε))

theorem mixing_real (hs : ∀ s, MeasurePreserving (translatePath s) μ μ)
    (hm : ∀ {A B : Set C(ℝ,ℝ)}, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => μ.real (A ∩ translatePath n ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)))
    {A B : Set C(ℝ,ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun t : ℝ => μ.real (A ∩ translatePath t ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)) := by
  refine tendsto_real_of_unit_translates (fun _ he => correlation_uniform hs hB he) ?_
  intro s
  have h := hm hA (measurable_translatePath s hB)
  rw [(hs s).measureReal_preimage hB.nullMeasurableSet] at h
  apply h.congr
  intro n
  have he : translatePath s ∘ translatePath n = translatePath (s+n) := funext (translatePath_add _ _)
  rw [← preimage_comp,he]

instance sectionLaw_probability (σ : ProbabilityMeasure Sheet) :
    IsProbabilityMeasure (sectionLaw σ) := by
  constructor
  rw [sectionLaw,Measure.map_apply measurable_sectionPath MeasurableSet.univ]
  simp

theorem section_mixing {σ : ProbabilityMeasure Sheet} (hσ : IsAirySheet σ)
    {A B : Set C(ℝ,ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := sectionLaw σ
    Tendsto (fun r : ℝ => μ.real (A ∩ translatePath r ⁻¹' B)) atTop
      (𝓝 (μ.real A * μ.real B)) :=
  mixing_real (section_stationary hσ) (fun ha hb => section_mixing_nat hσ ha hb) hA hB

end Shocks
end
