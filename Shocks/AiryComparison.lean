import Shocks.ExtendedAiry
open MeasureTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
noncomputable section
namespace Shocks

/-- The upper distribution functions at strictly increasing times determine
the probability of staying below the entire parabola. -/
theorem flat_cdf_of_extended {σ : ProbabilityMeasure Sheet} {P : ProbabilityMeasure LandscapeField}
    (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (μ : Measure C(ℝ,ℝ)) [IsFiniteMeasure μ]
    (hm : ∀ ⦃k : ℕ⦄ (t : Fin k → ℝ), StrictMono t → ∀ b : Fin k → ℝ,
      μ.real {f | ∀ i, f (t i) ≤ b i} = extendedCDF t b) (b : ℝ) :
    (flatLaw σ).real (Iic b) = μ.real (belowParabola b) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq ℝ
  apply tendsto_nhds_unique (grid_limit hσ h hd b)
  apply (grid_probability_limit μ hd b).congr
  intro n
  let t := (grid d n).orderEmbOfFin rfl
  rw [grid_event_eq d b n,hm t t.strictMono (fun i => b+(t i)^2)]
  exact extendedCDF_eq t _ b fun i => le_add_of_nonneg_right (sq_nonneg _)

end Shocks
end
