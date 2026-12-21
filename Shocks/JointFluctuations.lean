import Shocks.Joint
import Shocks.HeightCLT
import StationaryHorizon.LandscapeBound

/-! Theorem 1.4(iii) for the two directions of a stationary horizon. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

theorem Slopes.admissible {f : ℝ → ℝ} {d : ℝ} (h : Slopes f d) (hc : Continuous f) :
    Admissible f := by
  obtain ⟨A,B,_,_,hb⟩ := (h.toUC hc).upper
  intro a ha
  refine ⟨A + B^2/(4*a), fun x => ?_⟩
  have hh : f x ≤ A+B*|x| := EReal.coe_le_coe_iff.mp (hb x)
  have hsq : B*|x| - a*x^2 ≤ B^2/(4*a) := by
    rw [le_div_iff₀ (by positivity),← sq_abs x]
    nlinarith [sq_nonneg (B-2*a*|x|)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

theorem horizon_slopes (ha : HorizonLaws Q G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (d : ℝ) :
    ∀ᵐ ω ∂Q, Slopes (G ω d).val (2*d) := by
  let W := fun ω => (Real.sqrt 2)⁻¹ • ((G ω d).val - linearDriftPath (2*d))
  have hw : IsTwoSidedBrownianReal W Q := (ha.fixed_direction hd d).2.2
  have hg := brownian_two_sided_ae_linear_growth_provider Q (fun _ : Fin 1 => W)
    (fun _ => hw.1) (fun _ => hw.2.1)
  have hs : 0 < Real.sqrt 2 := by positivity
  filter_upwards [hg] with ω hω
  intro l hl
  have hab : Tendsto (fun x : ℝ => |x|) l atTop := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · exact tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id
    · exact tendsto_atTop_mono (fun x : ℝ => neg_le_abs x) tendsto_neg_atBot_atTop
  have he (x : ℝ) : G ω d x = Real.sqrt 2 * W ω x + 2*d*x := by
    change G ω d x = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (G ω d x - 2*d*x)) + 2*d*x
    rw [mul_inv_cancel_left₀ hs.ne', sub_add_cancel]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := (hω (ε / 2 / Real.sqrt 2) (by positivity)).1
  filter_upwards [hab.eventually (eventually_ge_atTop (R:ℝ)),
    hab.eventually (eventually_gt_atTop 0)] with x hx hx'
  have hn : x ≠ 0 := abs_pos.mp hx'
  have hb := mul_le_mul_of_nonneg_left (hR 0 x hx) hs.le
  rw [← mul_assoc,mul_div_cancel₀ _ hs.ne'] at hb
  rw [Real.dist_eq,he x,add_div,mul_div_cancel_right₀ _ hn,add_sub_cancel_right,
    abs_div,abs_mul,abs_of_pos hs]
  exact ((div_le_iff₀ hx').mpr hb).trans_lt (half_lt_self hε)

theorem horizon_mem_X (ha : HorizonLaws Q G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ ω ∂Q, ∃ p q : CFP, path p = (G ω (-θ)).val ∧ path q = (G ω θ).val ∧
      (p,q) ∈ X₀ θ := by
  filter_upwards [horizon_slopes ha hd (-θ),horizon_slopes ha hd θ,
    ha.order hd] with ω hn hp ho
  rw [mul_neg] at hn
  refine ⟨pack _ (hn.admissible (G ω (-θ)).val.continuous),
    pack _ (hp.admissible (G ω θ).val.continuous),rfl,rfl,
    ⟨⟨hn,hp⟩,?_⟩,(G ω (-θ)).2,(G ω θ).2⟩
  intro x y hxy
  have h := ho _ _ (neg_lt_self hθ).le x y hxy
  change G ω (-θ) y - G ω (-θ) x ≤ G ω θ y - G ω θ x at h
  change G ω θ x - G ω (-θ) x ≤ G ω θ y - G ω (-θ) y
  linarith

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped NNReal ENNReal

noncomputable section
namespace Shocks

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

def jointLeft (L : Ω → LandscapeField) (G : Ω → ℝ → PinnedPath)
    (θ t : ℝ) (ω : Ω) :=
  leftInterface (landscapeValue (L ω)) 0 t (leftShock (G ω (-θ)).val (G ω θ).val)
    (fun x => max (G ω (-θ) x) (G ω θ x))

def jointRight (L : Ω → LandscapeField) (G : Ω → ℝ → PinnedPath)
    (θ t : ℝ) (ω : Ω) :=
  rightInterface (landscapeValue (L ω)) 0 t (rightShock (G ω (-θ)).val (G ω θ).val)
    (fun x => max (G ω (-θ) x) (G ω θ x))

theorem joint_properties (ha : HorizonLaws Q G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (hb : ∀ᵐ ω ∂Q, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C)
    (hq : ∀ᵐ ω ∂Q, Quadrangle (landscapeValue (L ω)))
    {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    ∀ᵐ ω ∂Q, let J := heightGap L G θ t ω
      (Continuous J ∧ Monotone J ∧ Slopes J (4*θ)) ∧
      leftShock (fun _ => 0) J = jointLeft L G θ t ω ∧
      rightShock (fun _ => 0) J = jointRight L G θ t ω := by
  filter_upwards [horizon_mem_X ha hd hθ,hb,hq] with ω hx hh ho
  obtain ⟨p,q,hp,hq',he⟩ := hx
  obtain ⟨C,hC⟩ := hh
  have hw := difference_properties hC (landscape_slice_continuous (L ω) 0) ho ht hθ he.1
  have hij : difference (landscapeValue (L ω)) p q t = heightGap L G θ t ω := by
    funext x
    rw [difference,hp,hq']
    rfl
  rw [hij] at hw
  dsimp only [lowerFront,upperFront] at hw
  rw [hp,hq'] at hw
  exact hw

theorem shock_gaussian {θ : ℝ} (hθ : 0 < θ) :
    HasLaw (fun z : ℝ => -z/(4*θ)) (gaussianReal 0 ((4*θ)⁻¹).toNNReal)
      (gaussianReal 0 (4*θ).toNNReal) := by
  let ν := gaussianReal 0 (4*θ).toNNReal
  have hz := gaussianReal_const_mul (MeasurePreserving.id ν).hasLaw (-(4*θ)⁻¹)
  have hv : (NNReal.mk ((-(4*θ)⁻¹)^2) (sq_nonneg _) : ℝ≥0) * (4*θ).toNNReal =
      ((4*θ)⁻¹).toNNReal := by
    apply Subtype.ext
    change (-(4*θ)⁻¹)^2 * ((4*θ).toNNReal : ℝ) = (((4*θ)⁻¹).toNNReal : ℝ)
    simp only [Real.coe_toNNReal _ (show 0 ≤ 4*θ by positivity),
      Real.coe_toNNReal _ (show 0 ≤ (4*θ)⁻¹ by positivity)]
    field_simp
  rw [mul_zero,hv] at hz
  exact hz.congr (.of_forall fun z => by simp only [id_eq,div_eq_mul_inv]; ring)

theorem shock_limit_law {l : Filter ι} {Y : ι → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (h : TendstoInDistribution Y l (fun z : ℝ => -z/(4*θ)) (fun _ => Q)
      (gaussianReal 0 (4*θ).toNNReal)) :
    TendstoInDistribution Y l id (fun _ => Q)
      (gaussianReal 0 ((4*θ)⁻¹).toNNReal) := by
  refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable,?_⟩
  have hd := h.tendsto
  have eq : (⟨(gaussianReal 0 (4*θ).toNNReal).map (fun z : ℝ => -z/(4*θ)),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 ((4*θ)⁻¹).toNNReal).map id, inferInstance⟩ :=
    Subtype.ext ((shock_gaussian hθ).map_eq.trans Measure.map_id.symm)
  rw [eq] at hd
  exact hd

theorem joint_fluctuations (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    (hb : ∀ᵐ ω ∂Q, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C)
    {θ : ℝ} (hθ : 0 < θ) {T : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hT : Tendsto T l atTop) (ht : ∀ i, 0 < T i) :
    TendstoInMeasure Q (fun i ω => (Real.sqrt (T i))⁻¹ *
      (jointRight L G θ (T i) ω - jointLeft L G θ (T i) ω)) l 0 ∧
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * jointRight L G θ (T i) ω)
      l id (fun _ => Q) (gaussianReal 0 ((4*θ)⁻¹).toNNReal) ∧
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * jointLeft L G θ (T i) ω)
      l id (fun _ => Q) (gaussianReal 0 ((4*θ)⁻¹).toNNReal) := by
  have hH := proposition_4_6 hσ h hl hm hg hd ha hi hθ hT ht
  have he (i : ι) := joint_properties ha hd hb (landscape_quadrangle hσ h hl) hθ (ht i)
  let J := fun i => heightGap L G θ (T i)
  have hJ (i : ι) (x : ℝ) : AEMeasurable (fun ω => J i ω x) Q := by
    obtain ⟨W,hw,heq⟩ := centered_gap_law hσ h hl hm hg hd ha hi θ _ (ht i)
    have hp := Real.sqrt_pos.mpr (ht i)
    have hx := (ContinuousMap.measurable_eval x).comp_aemeasurable hw.aemeasurable_fst
    refine (hx.add ((hH.forall_aemeasurable i).const_mul (Real.sqrt (T i)))).congr ?_
    filter_upwards [heq] with ω hω
    change W ω x + Real.sqrt (T i) * ((Real.sqrt (T i))⁻¹ *
      heightGap L G θ (T i) ω 0) = heightGap L G θ (T i) ω x
    rw [← hω x,mul_inv_cancel_left₀ hp.ne',sub_add_cancel]
  have hM (ε : ℝ) (hε : 0 < ε) (_ : ε < 4*θ) :
      TendstoInMeasure Q (fun i ω => (Real.sqrt (T i))⁻¹ *
        envelope (4*θ) ε (J i ω)) l 0 := by
    have hm' := lemma_5_4 hσ h hl hm hg hd ha hi θ hε
    rw [tendstoInMeasure_iff_dist] at hm' ⊢
    exact fun r hr => (hm' r hr).comp hT
  obtain ⟨hw,hr,hle⟩ := lemma_5_1 (J := J) (d := 4*θ) (c := fun i => (Real.sqrt (T i))⁻¹)
    (by positivity) (.of_forall fun _ => by positivity) hJ
    (fun i => (he i).mono fun _ h => h.1) hH hM
  refine ⟨hw.congr_left ?_,shock_limit_law hθ (hr.congr ?_ .rfl),
    shock_limit_law hθ (hle.congr ?_ .rfl)⟩
  · intro i
    filter_upwards [he i] with ω h
    exact congrArg (fun x => (Real.sqrt (T i))⁻¹ * x) (congrArg₂ (· - ·) h.2.2 h.2.1)
  · intro i
    filter_upwards [he i] with ω h
    exact congrArg (fun x => (Real.sqrt (T i))⁻¹ * x) h.2.2
  · intro i
    filter_upwards [he i] with ω h
    exact congrArg (fun x => (Real.sqrt (T i))⁻¹ * x) h.2.1

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped NNReal ENNReal

noncomputable section
namespace Shocks

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

/-- Theorem 1.4(iii) on a realization of the stationary horizon, with both
interfaces started at their own initial endpoints. -/
theorem theorem_1_4_iii (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    {θ : ℝ} (hθ : 0 < θ) {T : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hT : Tendsto T l atTop) (ht : ∀ i, 0 < T i) :
    TendstoInMeasure Q (fun i ω => (Real.sqrt (T i))⁻¹ *
      (jointRight L G θ (T i) ω - jointLeft L G θ (T i) ω)) l 0 ∧
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * jointRight L G θ (T i) ω)
      l id (fun _ => Q) (gaussianReal 0 ((4*θ)⁻¹).toNNReal) ∧
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * jointLeft L G θ (T i) ω)
      l id (fun _ => Q) (gaussianReal 0 ((4*θ)⁻¹).toNNReal) := by
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,hσ,h⟩ := hp
  refine joint_fluctuations hσ h hl hm hg hd ha hi ?_ hθ hT ht
  rw [← hl.map_eq] at hc
  filter_upwards [ae_of_ae_map hl.aemeasurable hc] with ω hω
  exact ⟨C (L ω),hω⟩

end Shocks
end
