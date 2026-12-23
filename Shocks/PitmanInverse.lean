import Shocks.PitmanDrift

/-! Inversion by future minima for positive drift. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

theorem positive_slope_rises {a : ℝ} (ha : 0 < a) :
    ∀ᵐ w ∂wiener, Tendsto (slopePath a w) atTop atTop := by
  obtain ⟨μ,hμ,hb⟩ := standard_row_exists
  let X := fun w : C(ℝ,ℝ) => (⟨fun t : ℝ≥0 => w (t:ℝ),
    w.continuous.comp NNReal.continuous_coe⟩ : WienerPath)
  have hm : Measurable X :=
    ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (t:ℝ)
  have hp : MeasurePreserving X μ wiener := wiener_of_brownian hm hb.1
  have hg := brownian_two_sided_ae_linear_growth_provider μ (fun _ : Unit => id)
    (fun _ => hb.1) (fun _ => hb.2.1)
  change ∀ᵐ w ∂wiener, w ∈ slopePath a ⁻¹' risingPaths
  rw [← hp.map_eq]
  refine (ae_map_iff hm.aemeasurable ((measurable_slopePath a) measurableSet_risingPaths)).mpr ?_
  filter_upwards [hg] with w hw
  obtain ⟨R,hR⟩ := (hw (a/2) (half_pos ha)).1
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  change Tendsto (slopePath a (X w)) atTop atTop
  refine tendsto_atTop_mono' atTop ?_ (ht.const_mul_atTop (half_pos ha))
  filter_upwards [ht.eventually (eventually_ge_atTop (R:ℝ))] with t h
  have he := hR () (t:ℝ) (h.trans (le_abs_self _))
  simp only [id_eq,abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2)] at he
  change a/2*(t:ℝ) ≤ w t + a*t
  linarith [neg_le_abs (w t)]

/-- Proposition D.1(ii). The future-infimum formula holds simultaneously
for all times, for a measurable version of the recovered Brownian path. -/
theorem pitman_inverse_with_drift {a : ℝ} (ha : 0 < a) :
    ∃ B : WienerTriple → WienerPath, IdentDistrib B (slopePath a) tripleWiener wiener ∧
      ∀ᵐ w ∂tripleWiener, ∀ t, B w t =
        2 * sInf (driftRadius a w '' Ici t) - driftRadius a w t :=
  pitman_future_law (measurable_slopePath a).aemeasurable
    (positive_slope_rises ha) (pitman_with_drift a).symm

end Shocks
end
