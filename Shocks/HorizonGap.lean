import StationaryHorizon.LandscapeStationarity
import StationaryHorizon.HorizonBasin

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

/-- The centered difference only uses two evaluations of the direction path. -/
def directionGap (θ : ℝ) (Y : CadlagPath C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  Y.val θ - Y.val (-θ)

theorem measurable_directionGap (θ : ℝ) : Measurable (directionGap θ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hm (d : ℝ) : Measurable (fun p : CadlagPath C(ℝ, ℝ) => p.val d x) :=
    (ContinuousMap.measurable_eval x).comp (measurable_eval d)
  exact (hm θ).sub (hm (-θ))

def initialGap (G : Ω → ℝ → PinnedPath) (θ : ℝ) (ω : Ω) : C(ℝ, ℝ) :=
  (G ω θ).val - (G ω (-θ)).val

def heightGap (L : Ω → LandscapeField) (G : Ω → ℝ → PinnedPath)
    (θ t : ℝ) (ω : Ω) (x : ℝ) :=
  horizonFlow (landscapeValue ∘ L) G ω t θ x -
    horizonFlow (landscapeValue ∘ L) G ω t (-θ) x

theorem measurable_initialGap (hg : ∀ d, Measurable (fun ω => G ω d)) (θ : ℝ) :
    Measurable (initialGap G θ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hm (d : ℝ) : Measurable (fun ω => G ω d x) :=
    (ContinuousMap.measurable_eval x).comp (measurable_subtype_coe.comp (hg d))
  exact (hm θ).sub (hm (-θ))

/-- Project joint stationarity to the recentered difference. The value at zero
itself is deliberately retained in heightGap for the fluctuation theorem. -/
theorem centered_gap_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    (θ t : ℝ) (ht : 0 < t) :
    ∃ W : Ω → C(ℝ, ℝ), IdentDistrib W (initialGap G θ) Q Q ∧
      ∀ᵐ ω ∂Q, ∀ x, heightGap L G θ t ω x - heightGap L G θ t ω 0 = W ω x := by
  obtain ⟨Y,_,he,hy⟩ := landscape_invariance hσ h hl hm hg hd ha hi t ht
  refine ⟨directionGap θ ∘ Y,he.comp (measurable_directionGap θ),?_⟩
  filter_upwards [hy] with ω hω x
  change _ = (Y ω).val θ x - (Y ω).val (-θ) x
  rw [hω θ x,hω (-θ) x]
  unfold heightGap
  ring

/-- The linear-growth bound on two-sided Brownian motion suffices.
No independence between the two horizon directions is used here. -/
theorem horizon_linear_error (ha : HorizonLaws Q G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂Q, ∃ B : ℝ, ∀ x, |G ω d x - 2*d*x| ≤ B + ε*|x| := by
  let W := fun ω => (Real.sqrt 2)⁻¹ • ((G ω d).val - linearDriftPath (2*d))
  have hw : IsTwoSidedBrownianReal W Q := (ha.fixed_direction hd d).2.2
  have hg := brownian_two_sided_ae_linear_growth_provider Q (fun _ : Fin 1 => W)
    (fun _ => hw.1) (fun _ => hw.2.1)
  have hs : 0 < Real.sqrt 2 := by positivity
  filter_upwards [hg] with ω hω
  obtain ⟨A,_,hb⟩ := (hω (ε / Real.sqrt 2) (by positivity)).2
  refine ⟨Real.sqrt 2*A,fun x => ?_⟩
  have h₁ : G ω d x - 2*d*x = Real.sqrt 2 * W ω x := by
    change _ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (G ω d x - 2*d*x))
    rw [mul_inv_cancel_left₀ hs.ne']
  rw [h₁,abs_mul,abs_of_pos hs]
  have h₂ := mul_le_mul_of_nonneg_left (hb 0 x) hs.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hs.ne'] at h₂
  exact h₂

theorem initialGap_error (ha : HorizonLaws Q G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (θ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂Q, ∃ B : ℝ, ∀ x, |initialGap G θ ω x - 4*θ*x| - ε*|x| ≤ B := by
  filter_upwards [horizon_linear_error ha hd θ (half_pos he),
    horizon_linear_error ha hd (-θ) (half_pos he)] with ω hp hn
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hn
  refine ⟨A+B,fun x => ?_⟩
  have hx : initialGap G θ ω x - 4*θ*x =
      (G ω θ x - 2*θ*x) - (G ω (-θ) x - 2*(-θ)*x) := by
    change G ω θ x - G ω (-θ) x - 4*θ*x = _
    ring
  rw [hx]
  exact sub_le_iff_le_add.mpr ((abs_sub _ _).trans (by linarith only [hA x,hB x]))

end Shocks
