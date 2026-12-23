import Shocks.MaximumLocation
import StationaryHorizon.CellRadius

/-! The open-system law in the convention of Theorem 1.2. We use the
density with respect to driftless Wiener measure. The deterministic
Gaussian likelihood factor is included in the normalizer. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def openNoise (ha : 0 ≤ a) (T : ℝ≥0) := (tiltedDriver ha T).map (fun w => -w)

def firstMin (T : ℝ≥0) (z : WienerPath) := firstMax T (-z)

theorem measurable_firstMin (T : ℝ≥0) : Measurable (firstMin T) :=
  (measurable_firstMax T).comp measurable_neg

theorem firstMin_spec (T : ℝ≥0) (z : WienerPath) :
    firstMin T z ≤ T ∧ ∀ t ≤ T, z (firstMin T z) ≤ z t := by
  obtain ⟨h,e⟩ := firstMax_spec T (-z)
  refine ⟨h,fun t ht => ?_⟩
  exact neg_le_neg_iff.mp ((le_recordValue (-z) ht).trans_eq e.symm)

theorem pitman_negative (T : ℝ≥0) (z : WienerPath) :
    pitmanPath (-z) T = z T - 2 * sInf (z '' Iic T) := by
  have hc : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have he : (⇑(-z)) '' Iic T = -(z '' Iic T) := by
    rw [← image_neg_eq_neg,image_image]
    rfl
  change 2 * sSup (⇑(-z) '' Iic T) - -z T = _
  rw [he,csSup_neg (nonempty_Iic.image z) (hc.bddBelow_image z.continuous.continuousOn)]
  ring

/-- With a = √2 θ the exponent is the one for ν^(−θ;T), up to
the constant −a²T/2, independent of the path. -/
theorem openNoise_density (ha : 0 ≤ a) (ht : 0 < T) :
    (openNoise ha T).toMeasure = (ENNReal.ofReal (tiltMass a T))⁻¹ •
      wiener.withDensity (fun z => ENNReal.ofReal
        (exp (a*(z T - 2*sInf (z '' Iic T)) - a^2*(T:ℝ)/2))) := by
  rw [openNoise,ProbabilityMeasure.toMeasure_map,tiltedDriver_eq ha ht,
    Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  ext A hA
  let W := fun z : WienerPath => tiltWeight T a (pitmanPath (-z) T)
  have hw : Measurable W := (measurable_tiltWeight T a).comp
    ((ContinuousMap.measurable_eval T).comp (continuous_pitmanPath.measurable.comp measurable_neg))
  rw [Measure.map_apply measurable_neg hA,rawTilt,withDensity_apply _ (measurable_neg hA),
    withDensity_apply _ hA]
  have he := wiener_neg_law.lintegral_comp (hw.indicator hA)
  simp only [indicator,W,neg_neg] at he
  rw [← lintegral_indicator (measurable_neg hA),← lintegral_indicator hA]
  simp only [indicator,mem_preimage]
  simp only [pitman_negative,tiltWeight] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro z
  by_cases hz : -z ∈ A
  · simp [hz,tiltWeight]
  · simp [hz]

def minFraction (T : ℝ≥0) (z : WienerPath) := (firstMin T z : ℝ) / (T:ℝ)

theorem measurable_minFraction (T : ℝ≥0) : Measurable (minFraction T) :=
  (measurable_maxFraction T).comp measurable_neg

/-- Equation (1.4). The minimum location divided by the window
length tends in law to the uniform distribution. -/
theorem theorem_1_2_location {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun T => (openNoise (mul_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hθ).le T).map
      (minFraction T)) atTop (𝓝 uniformInterval) := by
  have ha : 0 < √2*θ := by positivity
  apply (maxFraction_limit ha).congr
  intro T
  apply ProbabilityMeasure.toMeasure_injective
  have he : (minFraction T) ∘ (fun w => -w) = maxFraction T := by
    funext w
    simp [minFraction,firstMin,maxFraction]
  simp only [openNoise,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_minFraction T) (measurable_neg (G := WienerPath)),he]

end Shocks
end
