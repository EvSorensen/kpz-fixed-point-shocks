import Shocks.ShiftRows

/-! At a deterministic cut the past and its gap increment are
independent of the fresh right profile. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology Real
open scoped NNReal
noncomputable section
namespace Shocks

theorem pull_product_indep {Ω A B E F : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω → A × B} (h : MeasurePreserving T P (μ.prod ν))
    {f : A → E} {g : B → F} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω => f (T ω).1) (fun ω => g (T ω).2) P := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S U hs hu
  have hi := (indepFun_prod (μ := μ) (ν := ν) hf hg).measure_inter_preimage_eq_mul S U hs hu
  have ha : MeasurableSet ((fun p : A × B => f p.1) ⁻¹' S) := (hf.comp measurable_fst) hs
  have hb : MeasurableSet ((fun p : A × B => g p.2) ⁻¹' U) := (hg.comp measurable_snd) hu
  rw [← h.measure_preimage (ha.inter hb).nullMeasurableSet,
    ← h.measure_preimage ha.nullMeasurableSet,← h.measure_preimage hb.nullMeasurableSet] at hi
  exact hi

variable {μ ν : Measure PinnedPath} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {θ : ℝ}

theorem freshRight_law
    (ha : is_two_sided_brownian_with_drift Subtype.val μ 2 (2*(-θ)))
    (hb : is_two_sided_brownian_with_drift Subtype.val ν 2 (2*θ)) (t : ℝ) :
    HasLaw (freshRight t) (halfShockLaw θ) (μ.prod ν) := by
  have h := (splitLines_law ha hb).comp (shiftRows_law ha hb t)
  have hh := (rightModel_law θ).comp (measurePreserving_snd.comp h)
  rw [show freshRight t = _ from (funext (freshRight_shift θ t)).symm]
  exact hh.hasLaw

theorem freshRight_independent
    (ha : is_two_sided_brownian_with_drift Subtype.val μ 2 (2*(-θ)))
    (hb : is_two_sided_brownian_with_drift Subtype.val ν 2 (2*θ))
    (hθ : 0 < θ) (s u t : ℝ) (hs : s ≤ u) (hu : u ≤ t) :
    IndepFun (fun p => (pastAt t p,gapAt (queuePair p) u - gapAt (queuePair p) s))
      (freshRight t) (μ.prod ν) := by
  have h := (splitLines_law ha hb).comp (shiftRows_law ha hb t)
  have hi := pull_product_indep h
    ((measurable_pastTest (s-t) (u-t)).comp (measurable_pastRows θ)) (measurable_rightModel θ)
  refine hi.congr ?_ (ae_of_all _ (freshRight_shift θ t))
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (brownian_slope ha),
    measurePreserving_snd.quasiMeasurePreserving.ae (brownian_slope hb)] with p h₁ h₂
  have hlt : 2*(-θ) < 2*θ := by linarith
  have h₁' := affine_slope (c := 1) zero_lt_one t 0 h₁
  have h₂' := affine_slope (c := 1) zero_lt_one t 0 h₂
  simp only [one_mul,add_zero] at h₁' h₂'
  exact (pastTest_eq (p := shiftRows t p) (θ := θ) h₁' h₂' hlt
    (sub_nonpos.mpr (hs.trans hu)) (sub_nonpos.mpr hu)).trans (pastTest_shift h₁ h₂ hlt s u t)

end Shocks
end
