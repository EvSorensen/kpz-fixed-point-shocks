import StationaryHorizon.HorizonGap
import StationaryHorizon.HorizonMoment
import StationaryHorizon.LandscapeStationarity
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Equation (4.7) from causality of the stationary Brownian queue. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues
open PathLaws.Cadlag StationaryHorizon Filter Set
open scoped NNReal Topology

noncomputable section
namespace Shocks

local notation "Half" => C(ℝ≥0, ℝ)

/-- Invert the quarter-speed rescaling of the negative half of an input.
The extension to positive times plays no role in the queue up to zero. -/
def recoverPast (a : ℝ) (w : Half) : PinnedPath :=
  ⟨⟨fun x => (w ((-4*x).toNNReal) - w 0) / Real.sqrt 2 + 2*a*x, by fun_prop⟩,
    by simp⟩

theorem measurable_recoverPast (a : ℝ) : Measurable (recoverPast a) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (((ContinuousMap.measurable_eval ((-4*x).toNNReal)).sub
    (ContinuousMap.measurable_eval 0)).div_const _).add_const _

theorem recoverPast_eq (a : ℝ) (p : PinnedPath) {x : ℝ} (hx : x ≤ 0) :
    recoverPast a (halves a p).1 x = p x := by
  have hn : 0 ≤ -4*x := by linarith
  change (quarterInput a p (-(((-4*x).toNNReal : ℝ))) - quarterInput a p (-0)) /
    Real.sqrt 2 + 2*a*x = p x
  simp only [quarterInput,affinePath_apply,Real.coe_toNNReal _ hn,
    neg_zero,mul_zero,add_zero,p.2,sub_zero,
    show 1/4 * -(-4*x) = x by ring]
  field_simp
  ring

theorem recoverFuture_eq (a : ℝ) (p : PinnedPath) {x : ℝ} (hx : 0 ≤ x) :
    (halves a p).2 ((4*x).toNNReal) / Real.sqrt 2 + 2*a*x = p x := by
  have hn : 0 ≤ 4*x := by positivity
  change quarterInput a p ((4*x).toNNReal : ℝ) / Real.sqrt 2 + 2*a*x = p x
  simp only [quarterInput,affinePath_apply,Real.coe_toNNReal _ hn,
    add_zero,p.2,sub_zero,show 1/4 * (4*x) = x by ring]
  field_simp
  ring

/-- Causality of the upper queue output. Its negative half, including the
normalizing constant, cannot see changes in the future lower input. -/
theorem queue_past_congr {A B Z : PinnedPath} {a b : ℝ}
    (ha : has_left_slope A a) (hz : has_left_slope Z b) (hab : a < b)
    (he : ∀ y : ℝ, y ≤ 0 → B y = A y) {x : ℝ} (hx : x ≤ 0) :
    (queue (B,Z)).2 x = (queue (A,Z)).2 x := by
  have hb : has_left_slope B a := by
    apply ha.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    simp only [he y hy]
  have hm (r : ℝ) (hr : r ≤ 0) :
      pastMax ((Z : ℝ → ℝ) - B) r = pastMax ((Z : ℝ → ℝ) - A) r := by
    unfold pastMax
    apply congrArg sSup
    apply Set.image_congr
    intro y hy
    simp only [Pi.sub_apply,he y (le_trans hy hr)]
  rw [queue_phi (queue_slopes hb hz hab).1,queue_phi (queue_slopes ha hz hab).1,
    he x hx,hm x hx,hm 0 le_rfl]

private theorem pull_indep {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} {F : Ω → E} (h : HasLaw F Q P)
    {u v : E → ℝ} (hu : Measurable u) (hv : Measurable v) (hi : IndepFun u v Q) :
    IndepFun (u ∘ F) (v ∘ F) P := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  have he := hi.measure_inter_preimage_eq_mul s t hs ht
  rw [← h.map_eq,Measure.map_apply_of_aemeasurable h.aemeasurable ((hu hs).inter (hv ht)),
    Measure.map_apply_of_aemeasurable h.aemeasurable (hu hs),
    Measure.map_apply_of_aemeasurable h.aemeasurable (hv ht)] at he
  exact he

theorem independent_queue_sides {ν : Fin 2 → Measure PinnedPath} [∀ i, IsProbabilityMeasure (ν i)]
    {a b x y : ℝ} (ha : is_two_sided_brownian_with_drift Subtype.val (ν 0) 2 (2*a))
    (hb : is_two_sided_brownian_with_drift Subtype.val (ν 1) 2 (2*b))
    (hab : a < b) (hx : x ≤ 0) (hy : 0 ≤ y) :
    IndepFun (fun p : Fin 2 → PinnedPath => (queue (p 0,p 1)).2 x) (fun p : Fin 2 → PinnedPath => p 0 y) (Measure.pi ν) := by
  let F (p : Fin 2 → PinnedPath) := ((halves a (p 0)).2, (halves a (p 0)).1, p 1)
  have hF : MeasurePreserving F (Measure.pi ν) (wiener.prod (wiener.prod (ν 1))) := by
    have h₁ := (measurePreserving_swap (μ := wiener) (ν := wiener)).comp (halves_law ha)
    exact (measurePreserving_prodAssoc wiener wiener (ν 1)).comp
      ((h₁.prod (MeasurePreserving.id (ν 1))).comp (measurePreserving_piFinTwo ν))
  let u (z : Half × PinnedPath) := (queue (recoverPast a z.1,z.2)).2 x
  let v (w : Half) := w ((4*y).toNNReal) / Real.sqrt 2 + 2*a*y
  have hu : Measurable u :=
    (ContinuousMap.measurable_eval x).comp (measurable_subtype_coe.comp
      (measurable_queue.comp (((measurable_recoverPast a).comp measurable_fst).prodMk
        measurable_snd)).snd)
  have hv : Measurable v := ((ContinuousMap.measurable_eval _).div_const _).add_const _
  have hi : IndepFun (u ∘ Prod.snd) (v ∘ Prod.fst) (wiener.prod (wiener.prod (ν 1))) :=
    (indepFun_prod hv hu).symm
  refine (pull_indep hF.hasLaw (hu.comp measurable_snd) (hv.comp measurable_fst) hi).congr
    ?_ (.of_forall fun p => recoverFuture_eq a (p 0) hy)
  filter_upwards [(measurePreserving_eval ν 0).quasiMeasurePreserving.ae (brownian_slope ha),
    (measurePreserving_eval ν 1).quasiMeasurePreserving.ae (brownian_slope hb)] with p h₀ h₁
  exact queue_past_congr (A := p 0) (Z := p 1) (B := recoverPast a (halves a (p 0)).1)
    h₀ h₁ (by linarith) (fun _ hy => recoverPast_eq a (p 0) hy) hx

/-- The high-direction horizon on the left and low-direction horizon on
the right are independent at every pair of fixed observation points. -/
theorem opposite_sides {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    {a b x y : ℝ} (hab : a < b) (hx : x ≤ 0) (hy : 0 ≤ y) :
    IndepFun (fun ω => G ω b x) (fun ω => G ω a y) P := by
  let d : Fin 2 → ℝ := ![a,b]
  have hd : StrictMono d := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    rw [hi,hj]
    exact hab
  obtain ⟨ν,hp,hw,hl⟩ := h 2 d hd
  let _ (i : Fin 2) := hp i
  have hm (i : Fin 2) (z : ℝ) : Measurable (fun p : Fin 2 → PinnedPath => p i z) :=
    (ContinuousMap.measurable_eval z).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hi := independent_queue_sides (ν := ν) (a := a) (b := b) (hw 0) (hw 1) hab hx hy
  have ht : HasLaw (horizon 2) (profileLaw ν) (Measure.pi ν) :=
    ⟨(measurable_horizon 2).aemeasurable,rfl⟩
  apply pull_indep hl (hm 1 x) (hm 0 y)
  rw [← ht.map_eq]
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht'
  rw [Measure.map_apply (measurable_horizon 2) (((hm 1 x) hs).inter ((hm 0 y) ht')),
    Measure.map_apply (measurable_horizon 2) ((hm 1 x) hs),
    Measure.map_apply (measurable_horizon 2) ((hm 0 y) ht')]
  exact hi.measure_inter_preimage_eq_mul s t hs ht'

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon
open scoped NNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem scaled_gaussian_difference {U V : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hi : IndepFun U V P) (hu : HasLaw U (gaussianReal m v) P)
    (hv : HasLaw V (gaussianReal m v) P) (c : ℝ) :
    HasLaw (fun ω => c * (U ω - V ω))
      (gaussianReal 0 (NNReal.mk (c^2) (sq_nonneg _) * (v+v))) P := by
  have hneg : HasLaw (fun ω => - V ω) (gaussianReal (-m) v) P := by
    simpa using gaussianReal_const_mul hv (-1)
  have hind : IndepFun U (fun ω => -V ω) P :=
    hi.comp measurable_id (measurable_id.neg)
  have hsum : HasLaw (fun ω => U ω - V ω) (gaussianReal 0 (v+v)) P := by
    refine ⟨hu.aemeasurable.sub hv.aemeasurable,?_⟩
    simpa only [add_neg_cancel, Pi.add_def, sub_eq_add_neg] using
      gaussianReal_add_gaussianReal_of_indepFun hind hu hneg
  simpa only [mul_zero] using gaussianReal_const_mul hsum c

theorem scaled_opposite {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (hu : HasLaw (fun ω => G ω θ (-(θ*t)))
      (gaussianReal (2*θ*(-(θ*t))) ⟨2*|-(θ*t)|,by positivity⟩) P)
    (hv : HasLaw (fun ω => G ω (-θ) (θ*t))
      (gaussianReal (2*(-θ)*(θ*t)) ⟨2*|θ*t|,by positivity⟩) P) :
    HasLaw (fun ω => (Real.sqrt t)⁻¹ * (G ω θ (-(θ*t)) - G ω (-θ) (θ*t)))
      (gaussianReal 0 ⟨4*θ,by positivity⟩) P := by
  have hn := mul_pos hθ ht
  have hi := opposite_sides h (neg_lt_self hθ) (neg_nonpos.mpr hn.le) hn.le
  rw [show 2*θ*(-(θ*t)) = 2*(-θ)*(θ*t) by ring,
    show (⟨2*|-(θ*t)|,by positivity⟩ : ℝ≥0) = ⟨2*|θ*t|,by positivity⟩ from
      Subtype.ext (by dsimp; rw [abs_neg])] at hu
  have hv' : (⟨(Real.sqrt t)⁻¹ ^ 2, sq_nonneg _⟩ : ℝ≥0) *
      (⟨2*|θ*t|,by positivity⟩ + ⟨2*|θ*t|,by positivity⟩) = ⟨4*θ,by positivity⟩ := by
    apply Subtype.ext
    change (Real.sqrt t)⁻¹ ^ 2 * (2*|θ*t| + 2*|θ*t|) = 4*θ
    rw [inv_pow, Real.sq_sqrt ht.le,abs_of_pos hn]
    field_simp
    ring
  exact hv' ▸ scaled_gaussian_difference hi hu hv (Real.sqrt t)⁻¹

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped NNReal ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

theorem horizon_value (h : HorizonLaws Q G) (a x : ℝ) :
    HasLaw (fun ω => G ω a x) (gaussianReal (2*a*x) ⟨2*|x|, by positivity⟩) Q := by
  have he : (fun ω => G ω a x - G ω a 0) = (fun ω => G ω a x) := by
    funext ω
    rw [(G ω a).2,sub_zero]
  have hu := h.gaussian_increment a 0 x
  rw [he] at hu
  simpa only [sub_zero] using hu

/-- The centered increments in (4.7) at opposite characteristics. -/
def centeredContrast (L : Ω → LandscapeField) (G : Ω → ℝ → PinnedPath) (θ t : ℝ) (ω : Ω) :=
  let H := horizonFlow (landscapeValue ∘ L) G ω t
  (Real.sqrt t)⁻¹ * ((H θ (-(θ*t)) - H θ 0) - (H (-θ) (θ*t) - H (-θ) 0))

/-- A finite-time strengthening of (4.7). After projecting invariance, the
opposite-side evaluations are independent Gaussian variables of equal mean. -/
theorem equation_4_7 [IsProbabilityMeasure Q] (hσ : IsAirySheet σ)
    (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    HasLaw (centeredContrast L G θ t) (gaussianReal 0 ⟨4*θ, by positivity⟩) Q := by
  obtain ⟨Y,_,he,hy⟩ := landscape_invariance hσ h hl hm hg hd ha hi t ht
  let F := fun p : CadlagPath C(ℝ, ℝ) =>
    (Real.sqrt t)⁻¹ * (p.val θ (-(θ*t)) - p.val (-θ) (θ*t))
  have hx (d x : ℝ) : Measurable (fun p : CadlagPath C(ℝ, ℝ) => p.val d x) :=
    (ContinuousMap.measurable_eval x).comp (measurable_eval d)
  have hf : Measurable F := measurable_const.mul ((hx _ _).sub (hx _ _))
  have hid := he.comp hf
  have hco : F ∘ Y =ᵐ[Q] centeredContrast L G θ t := by
    filter_upwards [hy] with ω hw
    simp only [Function.comp_apply,F,centeredContrast,hw]
  have hN := scaled_opposite ha hθ ht (horizon_value ha _ _) (horizon_value ha _ _)
  refine ⟨hid.aemeasurable_fst.congr hco,?_⟩
  exact (Measure.map_congr hco.symm).trans (hid.map_eq.trans hN.map_eq)

end Shocks
end
