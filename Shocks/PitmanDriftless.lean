import Shocks.PitmanFinite
import Shocks.PathTests

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

/-- Driftless case of the forward Pitman theorem as an equality of
laws on continuous paths on the half-line. -/
theorem pitman_driftless :
    IdentDistrib pitmanPath radialWiener wiener tripleWiener := by
  have hp := continuous_pitmanPath.measurable
  refine ⟨hp.aemeasurable,measurable_radialWiener.aemeasurable,?_⟩
  have : IsProbabilityMeasure (wiener.map pitmanPath) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (tripleWiener.map radialWiener) :=
    (Measure.isProbabilityMeasure_map_iff measurable_radialWiener.aemeasurable).mpr inferInstance
  apply pathLaw_ext
  intro S g hS hg
  have hm := measurable_historyWeight S hg
  rw [lintegral_map hm hp,lintegral_map hm measurable_radialWiener]
  obtain ⟨b,hb⟩ := S.bddAbove
  obtain ⟨s,hs⟩ := exists_gt b
  have hs' : 0 < s := (show 0 ≤ b from zero_le).trans_lt hs
  have hh (t) (ht : t ∈ S) : 0 < t ∧ t < s := ⟨hS t ht,lt_of_le_of_lt (hb ht) hs⟩
  simpa only [mul_one] using pitman_radial_finite hs' hh hg
    (show Measurable (fun _ : ℝ => (1:ℝ≥0∞)) from measurable_const)

end Shocks
end
