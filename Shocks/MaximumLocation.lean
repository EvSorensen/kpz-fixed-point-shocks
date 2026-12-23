import Shocks.Fraction
import Shocks.UniformInterval

/-! Theorem 1.2, equation (1.4), in the negative driver convention.
The open-system noise is minus the tilted driver. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def maxFraction (T : ℝ≥0) (w : WienerPath) := (firstMax T w : ℝ) / (T:ℝ)

theorem measurable_maxFraction (T : ℝ≥0) : Measurable (maxFraction T) :=
  (measurable_firstMax T).coe_nnreal_real.div_const _

theorem maxFraction_mem (T : ℝ≥0) (w : WienerPath) : maxFraction T w ∈ Icc 0 1 :=
  ⟨div_nonneg (firstMax T w).2 T.2,div_le_one_of_le₀ (firstMax_spec T w).1 T.2⟩

theorem maxFraction_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T => (tiltedDriver ha.le T).map (maxFraction T)) atTop (𝓝 uniformInterval) := by
  apply uniformInterval_limit
  · intro T
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_maxFraction T).aemeasurable measurableSet_Icc).mpr
      (ae_of_all _ (maxFraction_mem T))
  intro x hx hx'
  let s : ℝ≥0 := ⟨x,hx.le⟩
  have hs : 0 < s := hx
  have hs' : s ≤ 1 := hx'
  apply (fraction_firstBy ha hs hs').congr'
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T hT
  have he : maxFraction T ⁻¹' Iic x = firstBy T (s*T) := by
    ext w
    exact div_le_iff₀ (show (0:ℝ) < T from hT)
  rw [Measure.real_def,Measure.real_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_maxFraction T) measurableSet_Iic,he]

end Shocks
end
