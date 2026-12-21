import Shocks.HorizonGap
import Shocks.StationaryEnvelope

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Topology

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

/-- Lemma 5.4. The two horizons use the same landscape. Work with the
stationary centered difference as one continuous path. -/
theorem lemma_5_4 (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    (θ : ℝ) {ε : ℝ} (he : 0 < ε) :
    TendstoInMeasure Q
      (fun t ω => (Real.sqrt t)⁻¹ * envelope (4*θ) ε (heightGap L G θ t ω)) atTop 0 := by
  have hb : ∀ᵐ ω ∂Q, ∃ B, initialGap G θ ω ∈ band (4*θ) ε B :=
    initialGap_error ha hd θ he
  refine stationary_envelope (J := heightGap L G θ) (c := fun t => (Real.sqrt t)⁻¹)
    (measurable_initialGap hg θ).aemeasurable hb ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact centered_gap_law hσ h hl hm hg hd ha hi θ t ht
  · exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  · exact Eventually.of_forall fun _ => by positivity

end Shocks
