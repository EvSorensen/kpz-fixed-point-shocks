import Shocks.HorizonIntensity

/-! Normalize the crossing intensity. The two increments have means
2θ and −2θ, without any independence assumption between the directions. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {G : Ω → ℝ → PinnedPath} {θ t : ℝ}

theorem nu_shockIntensity_mass (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) : shockIntensity (nu Q G θ) univ = ENNReal.ofReal (4*θ) := by
  have : IsProbabilityMeasure (nu Q G θ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_horizonPair hg θ).aemeasurable).mpr inferInstance
  have hz := (nu_ordered hg hd ha hθ).mono fun z h => properGap_of_ordered hθ h
  rw [shockIntensity_mass hz]
  have hm : Measurable (fun z : InitialPair => ENNReal.ofReal (gapAt z 1 - gapAt z 0)) := by
    unfold gapAt
    fun_prop
  rw [nu,lintegral_map hm (measurable_horizonPair hg θ)]
  let X := fun d ω => G ω d 1 - G ω d 0
  have he (d) : (∫ ω, X d ω ∂Q) = 2*d := by
    simpa only [sub_zero,mul_one] using
      (ha.gaussian_increment d 0 1).integral_eq.trans integral_id_gaussianReal
  have hi (d : ℝ) (hd' : d ≠ 0) : Integrable (X d) Q := by
    by_contra h
    exact (mul_ne_zero two_ne_zero hd') ((he d).symm.trans (integral_undef h))
  have hn : ∀ᵐ ω ∂Q, 0 ≤ X θ ω - X (-θ) ω := by
    filter_upwards [ha.order hd] with ω ho
    exact sub_nonneg.mpr (ho _ _ (neg_lt_self hθ).le 0 1 zero_le_one)
  have hw (ω) : gapAt (horizonPair G θ ω) 1 - gapAt (horizonPair G θ ω) 0 =
      X θ ω - X (-θ) ω := by
    simp only [gapAt,horizonPair,X]
    ring
  simp_rw [hw]
  have h₁ := hi θ hθ.ne'
  have h₂ := hi (-θ) (neg_ne_zero.mpr hθ.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (fun ω => X θ ω - X (-θ) ω) Q from h₁.sub h₂) hn,integral_sub h₁ h₂,he,he]
  congr 1
  ring

def crossingLaw (θ : ℝ) (ν : Measure InitialPair) :=
  (ENNReal.ofReal (4*θ))⁻¹ • shockIntensity ν

theorem crossingLaw_probability (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G) (hθ : 0 < θ) :
    IsProbabilityMeasure (crossingLaw θ (nu Q G θ)) := by
  constructor
  rw [crossingLaw,Measure.smul_apply,nu_shockIntensity_mass hg hd ha hθ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem crossingLaw_invariant (hp : IsDirectedLandscapeLaw P)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) (ht : 0 < t) :
    ((slabLawAt P ht).prod (crossingLaw θ (nu Q G θ))).map (Function.uncurry evolveFrame) =
      crossingLaw θ (nu Q G θ) := by
  have : SFinite (nu Q G θ) := by unfold nu; infer_instance
  have : SFinite (shockIntensity (nu Q G θ)) := by unfold shockIntensity; infer_instance
  have : SFinite (slabLawAt P ht) := by unfold slabLawAt; infer_instance
  have := crossingLaw_probability hg hd ha hθ
  have he : (slabLawAt P ht).prod (crossingLaw θ (nu Q G θ)) =
      (ENNReal.ofReal (4*θ))⁻¹ • ((slabLawAt P ht).prod (shockIntensity (nu Q G θ))) := by
    ext s hs
    rw [Measure.prod_apply_symm hs,Measure.smul_apply,Measure.prod_apply_symm hs]
    simp [crossingLaw]
  rw [he,Measure.map_smul,nu_shockIntensity_invariant hp hg hd ha hθ ht]
  · rfl
  · exact measurable_evolveFrame.aemeasurable

theorem crossingLaw_support (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) :
    ∀ᵐ z ∂crossingLaw θ (nu Q G θ), z ∈ orderedPairs θ ∧ z ∈ strictFrame := by
  rw [ae_iff,crossingLaw,Measure.smul_apply,ae_iff.mp (shockIntensity_support hθ
    (nu_ordered hg hd ha hθ)),smul_zero]

set_option maxHeartbeats 800000 in
/-- The shock seen from a typical level of the stationary horizon.
Changing the Brownian representation of the horizon does not enter the
evolution argument. The law of the maximum still needs identification. -/
theorem crossingLaw_stationary (hp : IsDirectedLandscapeLaw P)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) (ht : 0 < t)
    {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
    {L : Ξ → LandscapeField} {F : Ξ → InitialPair}
    (hl : HasLaw L P.toMeasure R) (hf : HasLaw F (crossingLaw θ (nu Q G θ)) R)
    (hi : IndepFun (forwardSheets ∘ L) F R) :
    let f := maxPath ∘ F
    let b := fun ω => rightInterface (landscapeValue (L ω)) 0 t 0 (f ω)
    (∀ᵐ ω ∂ R, leftInterface (landscapeValue (L ω)) 0 t 0 (f ω) = b ω) ∧
    ∃ H : Ξ → C(ℝ,ℝ), HasLaw H ((crossingLaw θ (nu Q G θ)).map maxPath) R ∧
      ∀ᵐ ω ∂ R, ∀ x, recenter (b ω) (flow (landscapeValue (L ω)) 0 t (f ω)) x = H ω x := by
  let T := continuumLandscapeSlab 0 t ht ∘ L
  have hs : HasLaw T (slabLawAt P ht) R :=
    (hasLaw_map (P := P.toMeasure) (measurable_slab ht).aemeasurable).comp hl
  have hind : IndepFun T F R :=
    hi.comp (measurable_pi_apply (⟨t,ht⟩ : Ioi (0:ℝ))) measurable_id
  let W := Function.uncurry evolveFrame ∘ (fun ω => (T ω,F ω))
  have hw : HasLaw W (crossingLaw θ (nu Q G θ)) R :=
    (show MeasurePreserving (Function.uncurry evolveFrame)
      ((slabLawAt P ht).prod (crossingLaw θ (nu Q G θ))) _ from
        ⟨measurable_evolveFrame,crossingLaw_invariant hp hg hd ha hθ ht⟩).hasLaw.comp
          (hind.hasLaw_prod hs hf)
  have hz := crossingLaw_support hg hd ha hθ
  refine shock_of_pair_law hp hl hθ ht hf hw hz ?_
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,hσ,h⟩ := hp
  rw [← hl.map_eq] at hc
  rw [← hf.map_eq] at hz
  filter_upwards [ae_of_ae_map hl.aemeasurable hc,landscape_quadrangle hσ h hl,
    ae_of_ae_map hf.aemeasurable hz] with ω hb ho hx
  exact evolveFrame_right hb ho ht hθ hx.1

end Shocks
end
