import Shocks.PitmanDrift

/-! Extending the conditional uniform law to stopped paths. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

theorem pathPair_ext {μ ν : Measure (WienerPath × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ (S : Finset ℝ≥0) (g : ℝ≥0 → ℝ → ℝ≥0∞) (F : ℝ → ℝ≥0∞),
      (∀ t ∈ S, 0 < t) → (∀ t, Measurable (g t)) → Measurable F →
      (∫⁻ p, historyWeight S g p.1 * F p.2 ∂μ) =
        ∫⁻ p, historyWeight S g p.1 * F p.2 ∂ν) : μ = ν := by
  classical
  apply Measure.ext_prod
  intro A B hA hB
  let f := fun (ρ : Measure (WienerPath × ℝ)) => (ρ.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have hf (ρ : Measure (WienerPath × ℝ)) (C : Set WienerPath) (hc : MeasurableSet C) :
      f ρ C = ρ (C ×ˢ B) := by
    unfold f
    rw [Measure.map_apply measurable_fst hc,
      Measure.restrict_apply (measurable_fst hc)]
    rfl
  have hi : IsFiniteMeasure (f μ) := by unfold f; infer_instance
  have he (C : Set WienerPath) (hc : C ∈ pathTests) : f μ C = f ν C := by
    obtain ⟨S,D,hS,hD,rfl⟩ := hc
    let g := fun t => (D t).indicator (fun _ => (1:ℝ≥0∞))
    let F := B.indicator (fun _ => (1:ℝ≥0∞))
    let E := {w : WienerPath | ∀ t ∈ S, w t ∈ D t}
    have hE : MeasurableSet E := by
      simp only [E,ofPred_forall]
      exact MeasurableSet.biInter S.countable_toSet fun t _ => ContinuousMap.measurable_eval t (hD t)
    have hk (p : WienerPath × ℝ) :
        historyWeight S g p.1 * F p.2 = (E ×ˢ B).indicator (fun _ => (1:ℝ≥0∞)) p := by
      simp only [historyWeight,g,F,indicator,Finset.prod_boole,mem_prod,E,mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [hf _ _ hE,hf _ _ hE]
    simpa only [hk,lintegral_indicator (hE.prod hB),setLIntegral_const,one_mul] using
      h S g F hS (fun t => measurable_const.indicator (hD t)) (measurable_const.indicator hB)
  have hu : univ ∈ pathTests := ⟨∅,fun _ => univ,by simp,fun _ => .univ,by ext; simp⟩
  rw [← hf μ A hA,← hf ν A hA,ext_of_generate_finite pathTests pathTests_generate
    pathTests_pi he (he univ hu)]

variable {T : ℝ≥0}

theorem pitman_stopped_uniform (ht : 0 < T) {S : Finset ℝ≥0} {g : ℝ≥0 → ℝ → ℝ≥0∞}
    {F : ℝ → ℝ≥0∞} (hs : ∀ t ∈ S, 0 < t) (hg : ∀ t, Measurable (g t)) (hf : Measurable F) :
    (∫⁻ w, historyWeight S g (stopAt T (pitmanPath w)) * F (w T) ∂wiener) =
      ∫⁻ w, historyWeight S g (stopAt T (pitmanPath w)) *
        driverMean (fun p => F p.1) (pitmanPath w T) ∂wiener := by
  let D := S.filter (· < T)
  let C := S.filter (fun t => ¬t < T)
  let G := fun x => ∏ t ∈ C, g t x
  have hm : Measurable G := Finset.measurable_prod C fun t _ => hg t
  have he (w : WienerPath) :
      historyWeight S g (stopAt T w) = historyWeight D g w * G (w T) := by
    unfold historyWeight G
    rw [← Finset.prod_filter_mul_prod_filter_not S (· < T)]
    congr 1
    · apply Finset.prod_congr rfl
      intro t ht'
      simp only [stopAt,ContinuousMap.coe_mk,min_eq_left (Finset.mem_filter.mp ht').2.le]
    · apply Finset.prod_congr rfl
      intro t ht'
      simp only [stopAt,ContinuousMap.coe_mk,min_eq_right (le_of_not_gt (Finset.mem_filter.mp ht').2)]
  have hd : ∀ t ∈ D, 0 < t ∧ t < T :=
    fun t h => ⟨hs t (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have hf' : Measurable (fun p : ℝ × ℝ => F p.1) := hf.comp measurable_fst
  have hG : Measurable (fun p : ℝ × ℝ => G p.2 * F p.1) := (hm.comp measurable_snd).mul hf'
  have hh := pitman_history_uniform ht hd hg hG
  simpa only [he,mul_assoc,Function.comp_apply,driverMean_weight hf'] using hh

def driverPair (T : ℝ≥0) (w : WienerPath) := (stopAt T (pitmanPath w),w T)

def randomPair (T : ℝ≥0) (p : WienerPath × ℝ × ℝ) :=
  (stopAt T (pitmanPath p.1),pitmanPath p.1 T * p.2.1 / p.2.2)

theorem measurable_driverPair (T : ℝ≥0) : Measurable (driverPair T) :=
  ((stopAt_measurable T).comp continuous_pitmanPath.measurable).prodMk
    (ContinuousMap.measurable_eval T)

theorem measurable_randomPair (T : ℝ≥0) : Measurable (randomPair T) := by
  have hp : Measurable (fun p : WienerPath × ℝ × ℝ => pitmanPath p.1) :=
    continuous_pitmanPath.measurable.comp measurable_fst
  exact ((stopAt_measurable T).comp hp).prodMk ((((ContinuousMap.measurable_eval T).comp hp).mul
    measurable_snd.fst).div measurable_snd.snd)

theorem pitman_driver_law (ht : 0 < T) :
    wiener.map (driverPair T) =
      (wiener.prod (stripLaw (entranceDensity 1))).map (randomPair T) := by
  have : IsProbabilityMeasure (stripLaw (entranceDensity 1)) := by
    rw [← (pitman_entrance_law zero_lt_one).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (pitman_entrance_law zero_lt_one).aemeasurable).mpr inferInstance
  apply pathPair_ext
  intro S g F hs hg hf
  have h : Measurable (fun p : WienerPath × ℝ => historyWeight S g p.1 * F p.2) :=
    ((measurable_historyWeight S hg).comp measurable_fst).mul (hf.comp measurable_snd)
  rw [lintegral_map h (measurable_driverPair T),lintegral_map h (measurable_randomPair T),
    lintegral_prod (fun a => historyWeight S g (randomPair T a).1 * F (randomPair T a).2) (h.comp (measurable_randomPair T)).aemeasurable]
  refine (pitman_stopped_uniform ht hs hg hf).trans ?_
  apply lintegral_congr_ae
  filter_upwards [pitman_positive ht] with w hw
  simp only [randomPair]
  rw [lintegral_const_mul _ (show Measurable (fun z : ℝ × ℝ =>
    F (pitmanPath w T * z.1 / z.2)) by fun_prop),direction_integral hw hf]

theorem pitman_driver_integral (ht : 0 < T) {F : WienerPath × ℝ → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ w, F (stopAt T (pitmanPath w),w T) ∂wiener) =
      ∫⁻ w, driverMean (fun z => F (stopAt T (pitmanPath w),z.1)) (pitmanPath w T) ∂wiener := by
  have : IsProbabilityMeasure (stripLaw (entranceDensity 1)) := by
    rw [← (pitman_entrance_law zero_lt_one).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (pitman_entrance_law zero_lt_one).aemeasurable).mpr inferInstance
  change (∫⁻ w, F (driverPair T w) ∂wiener) = _
  rw [← lintegral_map hf (measurable_driverPair T),pitman_driver_law ht,
    lintegral_map hf (measurable_randomPair T),lintegral_prod (fun a => F (randomPair T a))
      (hf.comp (measurable_randomPair T)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [pitman_positive ht] with w hw
  exact direction_integral hw (hf.comp (measurable_prodMk_left (x := stopAt T (pitmanPath w))))

end Shocks
end
