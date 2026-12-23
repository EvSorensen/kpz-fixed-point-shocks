import Shocks.RadialFronts
import Shocks.Characteristics
import StationaryHorizon.Affine

/-! The law of the random intercept in the radial scaling limit. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

open Real

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- Four independent standard two-sided Brownian motions. The first
supplies the additive path and the last three supply the radial path. -/
structure BrownianInputs (Q : Measure Ω) (B : Ω → FourPaths) : Prop where
  paths : ∀ i, IsTwoSidedBrownianReal (fun ω => B ω i) Q
  indep : iIndepFun (fun i ω => B ω i) Q

variable {B : Ω → FourPaths}

theorem BrownianInputs.slopes (hb : BrownianInputs Q B) [IsProbabilityMeasure Q] :
    ∀ᵐ ω ∂Q, ∀ i, Slopes (B ω i) 0 := by
  have hg := brownian_two_sided_ae_linear_growth_provider Q (fun i ω => B ω i)
    (fun i => (hb.paths i).1) (fun i => (hb.paths i).2.1)
  filter_upwards [hg] with ω hw i l hl
  have hab : Tendsto (fun x : ℝ => |x|) l atTop := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · exact tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id
    · exact tendsto_atTop_mono (fun x : ℝ => neg_le_abs x) tendsto_neg_atBot_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := (hw (ε/2) (half_pos hε)).1
  filter_upwards [hab.eventually (eventually_ge_atTop (R:ℝ)),
    hab.eventually (eventually_gt_atTop 0)] with x hx hx'
  rw [Real.dist_eq,sub_zero,abs_div]
  exact ((div_le_iff₀ hx').mpr (hR i x hx)).trans_lt (half_lt_self hε)

def scaleInputs (t : ℝ) (f : FourPaths) : FourPaths :=
  fun i => rescaleBrownianPath t⁻¹ (√t) (f i)

theorem measurable_scalePath (t : ℝ) :
    Measurable (rescaleBrownianPath t⁻¹ (√t)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact measurable_const.mul (ContinuousMap.measurable_eval (t⁻¹*x))

theorem measurable_scaleInputs (t : ℝ) : Measurable (scaleInputs t) :=
  Measurable.of_eval fun i => (measurable_scalePath t).comp (measurable_pi_apply i)

theorem radialData_scaled (B : FourPaths) (θ t : ℝ) :
    radialData (scaleInputs t B) θ = diffusiveData B θ t := by
  funext x
  simp only [radialData,diffusiveData,scaleInputs,rescaleBrownianPath,
    ContinuousMap.coe_mk,div_eq_inv_mul]

theorem scalePath_law {X : Ω → C(ℝ,ℝ)} (h : IsTwoSidedBrownianReal X Q)
    {t : ℝ} (ht : 0 < t) :
    IdentDistrib (rescaleBrownianPath t⁻¹ (√t) ∘ X) X Q Q := by
  have hu : is_two_sided_brownian_with_drift X Q 1 0 := by
    refine ⟨one_pos,?_⟩
    have hz : linearDriftPath 0 = 0 := by ext x; simp [linearDriftPath]
    simpa only [hz,sub_zero,Real.sqrt_one,inv_one,one_smul] using h
  have hs := is_two_sided_brownian_with_drift_rescale_provider Q X 1 0 hu
    t⁻¹ (√t) (by positivity) (by positivity)
  rw [sq_sqrt ht.le,abs_of_pos (inv_pos.mpr ht),mul_inv_cancel₀ ht.ne',mul_one,mul_zero] at hs
  exact identDistrib_two_sided_brownian_with_drift_provider Q Q _ _ _ _ hs hu


theorem BrownianInputs.scaling (hb : BrownianInputs Q B) {t : ℝ} (ht : 0 < t) :
    IdentDistrib (scaleInputs t ∘ B) B Q Q := by
  let ν := fun i => Q.map (fun ω => B ω i)
  have hm (i) := (hb.paths i).aemeasurable_and_zero_provider.1
  have h (i) : HasLaw (fun ω => B ω i) (ν i) Q := hasLaw_map (hm i)
  have h' (i) : HasLaw (fun ω => scaleInputs t (B ω) i) (ν i) Q := by
    have hd := scalePath_law (hb.paths i) ht
    exact ⟨hd.aemeasurable_fst,hd.map_eq⟩
  have hi := hb.indep.comp (fun _ => rescaleBrownianPath t⁻¹ (√t))
    (fun _ => measurable_scalePath t)
  exact (hi.hasLaw_pi h').identDistrib (hb.indep.hasLaw_pi h)

theorem BrownianInputs.pinned (hb : BrownianInputs Q B) :
    ∀ᵐ ω ∂Q, ∀ i, B ω i 0 = 0 :=
  ae_all_iff.mpr fun i => (hb.paths i).aemeasurable_and_zero_provider.2

theorem independent_opposite {X : Ω → C(ℝ,ℝ)} (h : IsTwoSidedBrownianReal X Q)
    {θ : ℝ} (hθ : 0 < θ) :
    let v : ℝ≥0 := ⟨θ,hθ.le⟩
    HasLaw (fun ω => X ω (-θ)) (gaussianReal 0 v) Q ∧
    HasLaw (fun ω => X ω θ) (gaussianReal 0 v) Q ∧
    IndepFun (fun ω => X ω (-θ)) (fun ω => X ω θ) Q := by
  let v : ℝ≥0 := ⟨θ,hθ.le⟩
  exact ⟨h.2.1.hasLaw_eval v,h.1.hasLaw_eval v,
    h.2.2.symm.comp (measurable_pi_apply v) (measurable_pi_apply v)⟩

theorem BrownianInputs.intercept_law (hb : BrownianInputs Q B) {θ : ℝ} (hθ : 0 < θ) :
    HasLaw (fun ω => intercept (B ω) θ)
      (gaussianReal 0 ((4*θ)⁻¹).toNNReal) Q := by
  let v : ℝ≥0 := ⟨θ,hθ.le⟩
  let U := fun f : C(ℝ,ℝ) => f (-θ) - f θ
  let V := fun f : C(ℝ,ℝ) => f (-θ) + f θ
  have hu : Measurable U :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hv : Measurable V :=
    (ContinuousMap.measurable_eval _).add (ContinuousMap.measurable_eval _)
  have hi := (hb.indep.indepFun (by decide : (0 : Fin 4) ≠ 1)).comp hu hv
  obtain ⟨hl₀,hr₀,hi₀⟩ := independent_opposite (hb.paths 0) hθ
  obtain ⟨hl₁,hr₁,hi₁⟩ := independent_opposite (hb.paths 1) hθ
  have hU : HasLaw (fun ω => U (B ω 0)) (gaussianReal 0 (v+v)) Q := by
    simpa [U,v] using scaled_gaussian_difference hi₀ hl₀ hr₀ 1
  have hV : HasLaw (fun ω => V (B ω 1)) (gaussianReal 0 (v+v)) Q := by
    refine ⟨hl₁.aemeasurable.add hr₁.aemeasurable,?_⟩
    simpa only [zero_add,Pi.add_def] using gaussianReal_add_gaussianReal_of_indepFun hi₁ hl₁ hr₁
  have h := scaled_gaussian_difference hi hU hV (4*θ)⁻¹
  have he : NNReal.mk (((4:ℝ)*θ)⁻¹^2) (sq_nonneg _) * (v+v+(v+v)) =
      ((4*θ)⁻¹).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    change (4*θ)⁻¹^2 * (θ+θ+(θ+θ)) = (4*θ)⁻¹
    field_simp
    ring
  rw [he] at h
  apply h.congr
  apply Eventually.of_forall
  intro ω
  simp only [Function.comp_apply,U,V,intercept]
  ring

end Shocks
end
