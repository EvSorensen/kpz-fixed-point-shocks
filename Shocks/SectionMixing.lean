import Shocks.AiryPeaks
import PathLaws.LastPassage.AiryActualTopRowLaw

/-! Integer shift mixing for the complete path law of an Airy section.
The cylinder step adapts the two-block calculation in the pinned DOV
dependency's AiryActualTopRowLaw.lean, retaining the correlation limit. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

open PathLaws.BrownianBridgeGibbs

theorem topRow_mixing {P : ProbabilityMeasure LineEnsemble}
    (hp : IsParabolicAiryLineEnsembleLaw P)
    {A B : Set C(ℝ,ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := (P.map airySheet_actualTopRow).toMeasure
    Tendsto (fun n : ℕ => μ.real (A ∩ translatePath n ⁻¹' B)) atTop
      (𝓝 (μ.real A * μ.real B)) := by
  obtain ⟨Q,hpad,hQ⟩ := hp
  intro μ
  have : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (P.map airySheet_actualTopRow).toMeasure)
  have hs : MeasurePreserving (translatePath 1) μ μ :=
    (airy_actualTopRow_stationary_ergodic Q hpad P hQ).1 1
  have hit (k : ℕ) : (translatePath 1)^[k] = translatePath k := by
    induction k with
    | zero =>
      funext f
      ext x
      simp [translatePath]
    | succ k ih =>
      rw [Function.iterate_succ,ih]
      funext f
      ext x
      simp [translatePath,add_assoc]
  simp_rw [← hit]
  refine ErgodicTheory.tendsto_inter_preimage_iterate_of_pi μ _ hs
    continuousCurveUpperCylinders_generate continuousCurveUpperCylinders_isPiSystem ?_ ?_ A B hA hB
  · intro S hS
    change @MeasurableSet _ (inferInstance : MeasurableSpace C(ℝ,ℝ)) S
    rw [continuousCurveUpperCylinders_generate]
    exact MeasurableSpace.measurableSet_generateFrom hS
  · intro S hS U hU
    obtain ⟨n,t,b,ht,rfl⟩ := upperCylinder_increasing_presentation hS
    obtain ⟨m,u,g,hu,rfl⟩ := upperCylinder_increasing_presentation hU
    simp only [hit,preimage_ofPred_eq,translatePath,ContinuousMap.coe_mk]
    obtain ⟨a, ha⟩ := ((Set.finite_range b).union (Set.finite_range g)).bddBelow
    have hb (i : Fin n) : a ≤ b i := ha (Or.inl (Set.mem_range_self i))
    have hg (j : Fin m) : a ≤ g j := ha (Or.inr (Set.mem_range_self j))
    have hab (i : Fin (n+m)) : a ≤ Fin.append b g i := by
      refine Fin.addCases ?_ ?_ i
      · simpa only [Fin.append_left] using hb
      · simpa only [Fin.append_right] using hg
    -- The two increasing blocks form an increasing tuple once all cross gaps are positive.
    have hsep : ∀ᶠ r : ℕ in atTop, ∀ i j, t i < u j + (r : ℝ) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (t i - u j))] with r hr
      exact (sub_lt_iff_lt_add'.mp hr)
    have horder : ∀ᶠ r : ℕ in atTop, StrictMono (Fin.append t (fun j => u j + (r : ℝ))) := by
      filter_upwards [hsep] with r hr
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [Fin.append_left] using
            (fun hij : i.castAdd m < j.castAdd m => ht (show i < j from hij))
        · simpa only [Fin.append_left, Fin.append_right] using
            (fun _ : i.castAdd m < j.natAdd n => hr i j)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · intro hij
          have hval : n + i.val < j.val := hij
          omega
        · simpa only [Fin.append_right] using
            (fun hij : i.natAdd n < j.natAdd n =>
              add_lt_add_of_lt_of_le (hu ((Fin.natAdd_lt_natAdd_iff n).mp hij))
                (le_refl (r : ℝ)))
    -- The intersection cylinder is the cylinder on the appended time tuple.
    have happ (r : ℕ) :
        {f : C(ℝ, ℝ) | ∀ i, f (Fin.append t (fun j => u j + (r : ℝ)) i) ≤ Fin.append b g i} =
          {f | ∀ i, f (t i) ≤ b i} ∩ {f | ∀ j, f (u j + (r : ℝ)) ≤ g j} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_add,
        Fin.append_left, Fin.append_right]
    rw [airy_actualTopRow_upper_cdf Q hpad P hQ t b ht a hb,
      airy_actualTopRow_upper_cdf Q hpad P hQ u g hu a hg]
    apply (tendsto_physicalAiryGapSeries_concat t u b g a hb hg).2.2.2.congr'
    filter_upwards [horder] with r hr
    rw [← happ r]
    exact (airy_actualTopRow_upper_cdf Q hpad P hQ _ _ hr a hab).symm

def reversePath (f : C(ℝ,ℝ)) : C(ℝ,ℝ) := ⟨fun x => f (-x),by fun_prop⟩

theorem measurable_reversePath : Measurable reversePath :=
  ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (-x)

theorem section_topRow {σ : ProbabilityMeasure Sheet} (hσ : IsAirySheet σ) :
    ∃ P : ProbabilityMeasure LineEnsemble, IsParabolicAiryLineEnsembleLaw P ∧
      sectionLaw σ = (P.map airySheet_actualTopRow).toMeasure.map reversePath := by
  have hs := (sheet_symmetries hσ).2
  obtain ⟨P,hP,_,π,h₁,h₂,hw⟩ := hσ
  refine ⟨P,hP,?_⟩
  have hr : Measurable airySheetReflection :=
    ContinuousMap.measurable_iff_eval.mpr fun p => ContinuousMap.measurable_eval _
  have hf : (π.toMeasure.map Prod.fst) = P.toMeasure := by
    rw [← h₁,ProbabilityMeasure.toMeasure_map]
  have hg : (π.toMeasure.map Prod.snd) = σ.toMeasure := by
    rw [← h₂,ProbabilityMeasure.toMeasure_map]
  rw [sectionLaw,← hs,← hg,ProbabilityMeasure.toMeasure_map,← hf,
    Measure.map_map hr measurable_snd,Measure.map_map measurable_sectionPath (hr.comp measurable_snd),
    Measure.map_map measurable_airySheet_actualTopRow measurable_fst,
    Measure.map_map measurable_reversePath (measurable_airySheet_actualTopRow.comp measurable_fst)]
  apply Measure.map_congr
  filter_upwards [hw] with w h
  ext x
  simp [sectionPath,airySheetReflection,reversePath,airySheet_actualTopRow,h.1]


theorem section_mixing_nat {σ : ProbabilityMeasure Sheet} (hσ : IsAirySheet σ)
    {A B : Set C(ℝ,ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := sectionLaw σ
    Tendsto (fun n : ℕ => μ.real (A ∩ translatePath n ⁻¹' B)) atTop
      (𝓝 (μ.real A * μ.real B)) := by
  obtain ⟨P,hP,he⟩ := section_topRow hσ
  intro μ
  have h := topRow_mixing hP (measurable_reversePath hB) (measurable_reversePath hA)
  have hra (D : Set C(ℝ,ℝ)) (hd : MeasurableSet D) :
      μ.real D = (P.map airySheet_actualTopRow).toMeasure.real (reversePath ⁻¹' D) := by
    rw [show μ = _ from he,measureReal_def,Measure.map_apply measurable_reversePath hd]
    rfl
  rw [hra _ hA,hra _ hB,mul_comm]
  apply h.congr
  intro n
  have hw : B ∩ translatePath (-(n:ℝ)) ⁻¹' A =
      translatePath (-(n:ℝ)) ⁻¹' (A ∩ translatePath n ⁻¹' B) := by
    have hf : translatePath (n:ℝ) ∘ translatePath (-(n:ℝ)) = id := by
      funext f
      ext x
      simp [translatePath]
    rw [preimage_inter,← preimage_comp,hf,preimage_id,inter_comm]
  have hr : translatePath n ⁻¹' (reversePath ⁻¹' A) =
      reversePath ⁻¹' (translatePath (-(n:ℝ)) ⁻¹' A) := by
    have hf : reversePath ∘ translatePath n = translatePath (-(n:ℝ)) ∘ reversePath := by
      funext f
      ext x
      simp [translatePath,reversePath,add_comm]
    rw [← preimage_comp,← preimage_comp,hf]
  rw [hr,← preimage_inter,← hra _ (hB.inter (measurable_translatePath _ hA)),hw]
  exact (section_stationary hσ _).measureReal_preimage
    (hA.inter (measurable_translatePath _ hB)).nullMeasurableSet

end Shocks
end
