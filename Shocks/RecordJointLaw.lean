import Shocks.RecordModel

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

theorem joint_Iio_ext {E : Type*} [MeasurableSpace E] {μ ν : Measure (E × ℝ)}
    [IsFiniteMeasure μ] (h : ∀ (s : Set E), MeasurableSet s →
      ∀ a : ℝ, μ (s ×ˢ Iio a) = ν (s ×ˢ Iio a)) : μ = ν := by
  apply Measure.ext_prod_iff.mpr
  intro s t hs ht
  let proj := fun ρ : Measure (E × ℝ) => (ρ.restrict (Prod.fst ⁻¹' s)).map Prod.snd
  have he (ρ : Measure (E × ℝ)) (u : Set ℝ) (hu : MeasurableSet u) :
      proj ρ u = ρ (s ×ˢ u) := by
    unfold proj
    rw [Measure.map_apply measurable_snd hu,
      Measure.restrict_apply (measurable_snd hu),inter_comm]
    rfl
  have hp : proj μ = proj ν := by
    apply Measure.ext_of_generateFrom_of_iUnion (range (Iio : ℝ → Set ℝ)) (fun n => Iio (n:ℝ))
    · exact borel_eq_generateFrom_Iio ℝ
    · exact isPiSystem_Iio
    · apply eq_univ_of_forall
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n,hn⟩
    · exact fun n => ⟨n,rfl⟩
    · intro n
      rw [he _ _ measurableSet_Iio]
      exact measure_ne_top _ _
    · rintro _ ⟨a,rfl⟩
      rw [he _ _ measurableSet_Iio,he _ _ measurableSet_Iio]
      exact h s hs a
  rw [← he μ t ht,← he ν t ht,hp]

theorem recordSample_nonneg (T : ℝ≥0) :
    ∀ᵐ p ∂(gaussianReal 0 T).prod unitUniform, 0 ≤ (recordSample T p).2 := by
  have hu : ∀ᵐ u ∂unitUniform, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hv : ∀ᵐ p ∂(gaussianReal 0 T).prod unitUniform, p.2 ∈ Ioc (0:ℝ) 1 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hu
  exact hv.mono fun p h => (le_max_left _ _).trans (recordModel_ge T p.1 h)

theorem wiener_record_law {T : ℝ≥0} (ht : 0 < T) :
    IdentDistrib (fun w : WienerPath => (w T,recordValue w T)) (recordSample T)
      wiener ((gaussianReal 0 T).prod unitUniform) := by
  have hm : Measurable (fun w : WienerPath => (w T,recordValue w T)) :=
    (ContinuousMap.measurable_eval T).prodMk
      (recordValue_continuous.measurable.comp (measurable_id.prodMk measurable_const))
  refine ⟨hm.aemeasurable,(measurable_recordSample T).aemeasurable,?_⟩
  apply joint_Iio_ext
  intro s hs a
  rw [Measure.map_apply hm (hs.prod measurableSet_Iio)]
  rcases le_total 0 a with ha|ha
  · apply (ENNReal.add_left_inj (measure_ne_top (gaussianReal (2*a) T) (s ∩ Iio a))).mp
    exact (wiener_record_joint T ha hs).trans (recordModel_joint ht ha hs).symm
  · rw [Measure.map_apply (measurable_recordSample T) (hs.prod measurableSet_Iio)]
    have hw : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
    refine Eq.trans (measure_eq_zero_iff_ae_notMem.mpr ?_) (measure_eq_zero_iff_ae_notMem.mpr ?_).symm
    · filter_upwards [hw] with w h
      exact fun he => (not_lt_of_ge (ha.trans (h.symm.trans_le (le_recordValue w (show 0 ≤ T from zero_le))))) he.2
    · filter_upwards [recordSample_nonneg T] with p h
      exact fun he => (not_lt_of_ge (ha.trans h)) he.2

end Shocks
end
