import Shocks.SampleLaw
import Shocks.QueueIndependence

/-! Independence at a sampled queue contact. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def leftMark (z : InitialPair) := leftSide z.1
def rightMark (z : InitialPair) := rightSide z.2

theorem measurable_leftMark : Measurable leftMark :=
  continuous_leftSide.measurable.comp measurable_fst

theorem measurable_rightMark : Measurable rightMark :=
  continuous_rightSide.measurable.comp measurable_snd

theorem sampleLaw_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → Prop} (h : ∀ᵐ ω ∂P, A ω) (θ : ℝ) (Z : Ω → InitialPair) :
    ∀ᵐ p ∂sampleLaw θ P Z, A p.1 := by
  have ha : ∀ᵐ p ∂(P.prod volume).restrict (samplePoint Z ⁻¹' Ico 0 1), A p.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  rw [ae_iff,sampleLaw,levelWindow,Measure.smul_apply,smul_eq_mul,ae_iff.mp ha,mul_zero]

theorem sample_mark_eq (p : InputRows × ℝ)
    (h : queue_domain p.1.1 p.1.2) (hg : ProperGap (queuePair p.1)) :
    leftMark (samplePair queuePair p) = pastAt (samplePoint queuePair p) p.1 ∧
      rightMark (samplePair queuePair p) = freshRight (samplePoint queuePair p) p.1 := by
  rcases p with ⟨⟨B,Z⟩,a⟩
  simp only [samplePair,samplePoint,Function.comp_apply]
  refine ⟨?_,freshRight_at_level h hg a⟩
  rfl

theorem queue_domain_ae {μ ν : Measure PinnedPath} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ : ℝ} (hθ : 0 < θ)
    (ha : is_two_sided_brownian_with_drift Subtype.val μ 2 (2*(-θ)))
    (hb : is_two_sided_brownian_with_drift Subtype.val ν 2 (2*θ)) :
    ∀ᵐ p ∂μ.prod ν, queue_domain p.1 p.2 := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (brownian_slope ha),
    measurePreserving_snd.quasiMeasurePreserving.ae (brownian_slope hb)] with p h₁ h₂
  exact (queue_slopes h₁ h₂ (by linarith)).1

theorem continuous_row_section {f : ℝ → InputRows → WienerPath}
    (h : Continuous (Function.uncurry f)) (p : InputRows) : Continuous (fun t => f t p) :=
  h.comp (continuous_id.prodMk (continuous_const (y := p)))

theorem queue_crossing_product {μ ν : Measure PinnedPath} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ : ℝ} (hθ : 0 < θ)
    (ha : is_two_sided_brownian_with_drift Subtype.val μ 2 (2*(-θ)))
    (hb : is_two_sided_brownian_with_drift Subtype.val ν 2 (2*θ))
    {ρ : Measure InitialPair} (hz : MeasurePreserving queuePair (μ.prod ν) ρ)
    [IsProbabilityMeasure (crossingLaw θ ρ)] (hg : ∀ᵐ z ∂ρ, ProperGap z) :
    (crossingLaw θ ρ).map (fun z => (leftMark z,rightMark z)) =
      ((crossingLaw θ ρ).map leftMark).prod (halfShockLaw θ) := by
  have hp := hz.quasiMeasurePreserving.ae hg
  have hd := queue_domain_ae hθ ha hb
  have he : ∀ᵐ p ∂sampleLaw θ (μ.prod ν) queuePair,
      leftMark (samplePair queuePair p) = pastAt (samplePoint queuePair p) p.1 ∧
        rightMark (samplePair queuePair p) = freshRight (samplePoint queuePair p) p.1 :=
    (sampleLaw_ae (hd.and hp) θ queuePair).mono fun p h => sample_mark_eq p h.1 h.2
  exact crossingLaw_product (θ := θ) (ρ := halfShockLaw θ) hz hp measurable_leftMark measurable_rightMark
    (X := pastAt) (Y := freshRight) continuous_pastAt.measurable continuous_freshRight.measurable
    (continuous_row_section continuous_pastAt) (continuous_row_section continuous_freshRight)
    (freshRight_law ha hb) (freshRight_independent ha hb hθ) he

end Shocks
end
