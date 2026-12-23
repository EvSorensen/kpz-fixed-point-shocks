import Shocks.RadialTilt
import Shocks.PitmanDriftless

/-! The forward Pitman theorem with arbitrary drift. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0} {S : Finset ℝ≥0} {g : ℝ≥0 → ℝ → ℝ≥0∞}

theorem history_congr (hS : ∀ t ∈ S, t < T) (g : ℝ≥0 → ℝ → ℝ≥0∞)
    (w v : WienerPath) (h : EqOn w v (Iic T)) :
    historyWeight S g w = historyWeight S g v := by
  apply Finset.prod_congr rfl
  intro t ht
  rw [h (show t ∈ Iic T from (hS t ht).le)]

theorem pitman_congr (w v : WienerPath) (h : EqOn w v (Iic T)) :
    EqOn (pitmanPath w) (pitmanPath v) (Iic T) := by
  intro t ht
  have hh : EqOn w v (Iic t) := h.mono (Iic_subset_Iic.mpr ht)
  have hr : recordValue w t = recordValue v t := congrArg sSup hh.image_eq
  simp only [pitmanPath,ContinuousMap.coe_mk,hr,h ht]

theorem pitman_tilt_integral (ht : 0 < T) (a : ℝ)
    (hS : ∀ t ∈ S, 0 < t ∧ t < T) (hg : ∀ t, Measurable (g t)) :
    (∫⁻ w, historyWeight S g (pitmanPath (slopePath a w)) ∂wiener) =
      ∫⁻ w, historyWeight S g (driftRadius a w) ∂tripleWiener := by
  have hh := measurable_historyWeight S hg
  have hh' : Measurable (fun w => historyWeight S g (pitmanPath w)) :=
    hh.comp continuous_pitmanPath.measurable
  have he := history_congr (S := S) (T := T) (fun t h => (hS t h).2) g
  have he' (w v : WienerPath) (h : EqOn w v (Iic T)) :=
    he _ _ (pitman_congr w v h)
  have hf : Measurable (fun z : ℝ × ℝ => tiltWeight T a z.1) :=
    (measurable_tiltWeight T a).comp measurable_fst
  have hk : Measurable (fun w : WienerPath =>
      historyWeight S g w * driverMean (fun z => tiltWeight T a z.1) (w T)) :=
    hh.mul ((measurable_driverMean hf).comp (ContinuousMap.measurable_eval _))
  refine (wiener_tilt_integral ht a hh' he').trans ?_
  refine (pitman_history_uniform ht hS hg hf).trans ?_
  exact (pitman_driftless.comp hk).lintegral_eq.trans (radial_tilt_integral ht a hh he).symm

/-- Proposition D.1(i). For every real drift, the Pitman transform
has the path law of a three-dimensional Brownian norm with the same
drift on one axis. -/
theorem pitman_with_drift (a : ℝ) :
    IdentDistrib (pitmanPath ∘ slopePath a) (driftRadius a) wiener tripleWiener := by
  have hp := continuous_pitmanPath.measurable.comp (measurable_slopePath a)
  have hr := measurable_driftRadius a
  refine ⟨hp.aemeasurable,hr.aemeasurable,?_⟩
  have : IsProbabilityMeasure (wiener.map (pitmanPath ∘ slopePath a)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (tripleWiener.map (driftRadius a)) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  apply pathLaw_ext
  intro S g hS hg
  have hm := measurable_historyWeight S hg
  rw [lintegral_map hm hp,lintegral_map hm hr]
  obtain ⟨b,hb⟩ := S.bddAbove
  obtain ⟨T,hT⟩ := exists_gt b
  have ht : 0 < T := (show 0 ≤ b from zero_le).trans_lt hT
  exact pitman_tilt_integral ht a (fun t h => ⟨hS t h,lt_of_le_of_lt (hb h) hT⟩) hg

end Shocks
end
