import Shocks.Observed
import Shocks.PastIndependence
import StationaryHorizon.Construction

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath} {θ : ℝ}

theorem slab_cut (h : IsContinuumLandscapeLaw σ P)
    {r t : ℝ} (hr : 0 < r) (ht : r < t) :
    IndepFun (continuumLandscapeSlab 0 r hr) (continuumLandscapeSlab r t ht) P.toMeasure := by
  let A (i : ℚ × ℚ) : Domain := continuumMetricPoint i.1 i.2 0 r hr
  let B (j : ℚ × ℚ) : Domain := continuumMetricPoint j.1 j.2 r t ht
  have he : IndepFun (sampleSheet ∘ continuumLandscapeSlab 0 r hr)
      (sampleSheet ∘ continuumLandscapeSlab r t ht) P.toMeasure :=
    independent_time_cut h r A B (fun _ => le_rfl) (fun _ => le_rfl)
  have hi := he.comp sample_embedding.measurable_invFun sample_embedding.measurable_invFun
  have eq {s t : ℝ} (hst : s < t) :
      sample_embedding.invFun ∘ (sampleSheet ∘ continuumLandscapeSlab s t hst) =
      continuumLandscapeSlab s t hst :=
    funext fun _ => sample_embedding.leftInverse_invFun _
  rw [eq,eq] at hi
  exact hi

set_option maxHeartbeats 400000 in
theorem next_independent (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    {f : Ω → CFP × CFP} (hf : Measurable f) (hi : IndepFun L f Q) (n k : ℕ) :
    IndepFun (movingSheet L tick (tick_pos k) n) (observed L f n) Q := by
  let A := continuumLandscapeSlab 0 (tick n) (tick_pos n)
  let B := continuumLandscapeSlab (tick n) (tick n+tick k) (lt_add_of_pos_right _ (tick_pos k))
  have hAB : IndepFun A B P.toMeasure :=
    slab_cut h (tick_pos n) (lt_add_of_pos_right _ (tick_pos k))
  have ha : Measurable A := measurable_slab _
  have hb : Measurable B := measurable_slab _
  have hj := join_independent hf (ha.comp hm) (hb.comp hm)
    (hi.symm.comp measurable_id (ha.prodMk hb)) (pull_independent hl ha hb hAB)
  let U (z : (CFP × CFP) × Sheet) := frame (step z.2 z.1.1,step z.2 z.1.2)
  have hu : Measurable U := by
    have hx : Measurable (fun z : (CFP × CFP) × Sheet => z.2) := measurable_snd
    have h₁ := measurable_step.comp (hx.prodMk measurable_fst.fst)
    have h₂ := measurable_step.comp (hx.prodMk measurable_fst.snd)
    exact measurable_frame.comp (h₁.prodMk h₂)
  have hz := hj.symm.comp measurable_id hu
  exact hz

omit [IsProbabilityMeasure Q] in
theorem independent_reference (hi : IndepFun L G Q) (θ : ℝ) :
    IndepFun L (reference G θ) Q := by
  have hm : Measurable (fun w : ℝ → PinnedPath => unpackPair ((w (-θ)).val,(w θ).val)) :=
    measurable_unpackPair.comp ((measurable_subtype_coe.comp (measurable_pi_apply _)).prodMk
      (measurable_subtype_coe.comp (measurable_pi_apply _)))
  exact hi.comp measurable_id hm

set_option maxHeartbeats 800000 in
theorem reference_increment (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun L G Q)
    (hθ : 0 < θ) (n k : ℕ) :
    IdentDistrib (fun ω => rawGap (movingSheet L tick (tick_pos k) n ω,
      observed L (reference G θ) n ω) 0) (fun ω => heightGap L G θ (tick k) ω 0) Q Q := by
  have hi' : IndepFun (forwardSheets ∘ L) G Q := hi.comp measurable_forward measurable_id
  have hir : IndepFun (forwardSheets ∘ L) (horizonPair G θ) Q :=
    hi'.comp measurable_id (show Measurable (fun w : ℝ → PinnedPath =>
      ((w (-θ)).val,(w θ).val)) from
        (measurable_subtype_coe.comp (measurable_pi_apply _)).prodMk
          (measurable_subtype_coe.comp (measurable_pi_apply _)))
  have h₁ := next_independent h hl hm
    (measurable_unpackPair.comp (measurable_horizonPair hg θ)) (independent_reference hi θ) n k
  have hr := reference_law hσ h hl hm hg hd ha hi' hθ n
  have hu : HasLaw (observed L (reference G θ) n) (nu Q G θ) Q :=
    ⟨hr.aemeasurable_fst,hr.map_eq⟩
  have hp := h₁.hasLaw_prod (same_duration_law h hl (s := tick n) (tick_pos k)) hu
  have hv := (hasLaw_map (P := (P.toMeasure.map (continuumLandscapeSlab 0 (tick k)
    (tick_pos k))).prod (nu Q G θ)) measurable_observe.aemeasurable).comp hp
  have hx := observation_law hσ h hl
    (hasLaw_map (P := Q) (measurable_horizonPair hg θ).aemeasurable) hir hθ (tick_pos k)
    (nu_ordered hg hd ha hθ)
  exact (hv.identDistrib hx).comp measurable_fst

variable {A B : ℕ → Ω → InitialPair} {Z : Ω → InitialPair}

theorem observed_marginal (hm : ∀ n, Measurable (A n))
    (hs : ∀ n, IdentDistrib (B n) Z Q Q)
    (he : ∀ R : ℝ, 0 < R → Tendsto (fun n => Q {ω | pairMatch R (A n ω) (B n ω)})
      atTop (𝓝 1)) (x : ℝ)
    {u : InitialPair → C(ℝ,ℝ)} (hu : Measurable u)
    (hp : ∀ p q : InitialPair, p.1 x = q.1 x ∧ p.2 x = q.2 x → u p x = u q x) :
    TendstoInDistribution (fun n ω => u (A n ω) x) atTop (fun ω => u (Z ω) x)
      (fun _ => Q) Q := by
  have hx := (continuous_eval_const x).measurable.comp hu
  refine tendsto_of_match (Y := fun n ω => u (B n ω) x)
    (fun n => (hx.comp (hm n)).aemeasurable) (fun n => (hs n).comp hx) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (he (|x|+1) (by positivity))
    tendsto_const_nhds (fun n => measure_mono ?_) (fun _ => prob_le_one)
  exact fun ω hω => hp _ _ (hω x (abs_le.mp (by linarith)))

theorem observed_caps (hs : ∀ n, IdentDistrib (B n) Z Q Q)
    (hu : ∀ᵐ ω ∂Q, Slopes (Z ω).1 (-(2*θ))) (hw : ∀ᵐ ω ∂Q, Slopes (Z ω).2 (2*θ))
    {a : ℝ} (ha : 0 < a) : Controlled Q (fun R n ω => pairCaps a R (B n ω)) := by
  have h₁ := controlled_caps (fun n => (hs n).comp measurable_fst)
    (hu.mono fun ω hω => hω.admissible (Z ω).1.continuous) ha
  have h₂ := controlled_caps (fun n => (hs n).comp measurable_snd)
    (hw.mono fun ω hω => hω.admissible (Z ω).2.continuous) ha
  exact h₁.combine h₂ fun R S hR hS => ⟨max R S,lt_max_of_lt_left hR,fun _ =>
    .of_forall fun _ hp hq x => ⟨le_max_of_le_left (hp x),le_max_of_le_right (hq x)⟩⟩

set_option maxHeartbeats 1400000 in
theorem exclude_coupled (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hc : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun L G Q)
    (hθ : 0 < θ) {Z : Ω → CFP} (hz : Measurable Z) (hv : ∀ᵐ ω ∂Q, Z ω ∈ V θ)
    (hiZ : ∀ n, IdentDistrib (fun ω => pin (snapshot n (L ω) (Z ω))) Z Q Q)
    (hCLT : TendstoInDistribution
      (fun k ω => (Real.sqrt (tick k))⁻¹ * heightGap L G θ (tick k) ω 0)
      atTop id (fun _ => Q) (gaussianReal 0 (4*θ).toNNReal)) : False := by
  let f := splitV θ ∘ Z
  let A := observed L f
  let B := observed L (reference G θ)
  let D (n : ℕ) (ω : Ω) := offset (snapPair n (L ω) (f ω))
  let M (n : ℕ) (ω : Ω) := pin (snapshot n (L ω) (Z ω))
  have hf : Measurable f := (continuous_splitV θ).measurable.comp hz
  have hy : ∀ᵐ ω ∂Q, f ω ∈ Y θ := hv.mono fun _ hω => splitV_mem hθ hω
  have hi' : IndepFun (forwardSheets ∘ L) G Q := hi.comp measurable_forward measurable_id
  have hB : ∀ n, IdentDistrib (B n) (horizonPair G θ) Q Q :=
    reference_law hσ h hl hm hg hc ha hi' hθ
  have he : ∀ R : ℝ, 0 < R → Tendsto (fun n => Q {ω | pairMatch R (A n ω) (B n ω)})
      atTop (𝓝 1) := fun _ hr => observed_match hσ h hl hm hg hc ha hi' hθ hy hr
  have hs (n : ℕ) : IdentDistrib (M n) (M 0) Q Q := (hiZ n).trans (hiZ 0).symm
  have hV : ∀ᵐ ω ∂Q, M 0 ω ∈ V θ := (hiZ 0).symm.ae_mem_snd (measurableSet_V θ) hv
  obtain ⟨C,_,hb⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  have hmet := landscape_metric h
  rw [← hl.map_eq] at hb hmet
  have hmax (n : ℕ) : ∀ᵐ ω ∂Q, ∀ x, path (M n ω) x =
      max ((A n ω).1 x) (D n ω + (A n ω).2 x) - max 0 (D n ω) := by
    filter_upwards [ae_of_ae_map hl.aemeasurable hb] with ω hw x
    have hx : snapshot n (L ω) (Z ω) = joinProfiles (snapPair n (L ω) (f ω)) := by
      simp only [snapPair,snapshot,step_eq hw]
      exact splitV_evolution hw (landscape_slice_continuous _ _) _ θ (Z ω)
    unfold M
    rw [hx]
    exact centered_join _ _
  have hu : ∀ᵐ ω ∂Q, Slopes (horizonPair G θ ω).1 (-(2*θ)) := by
    rw [← mul_neg]
    exact horizon_slopes ha hc (-θ)
  have hw : ∀ᵐ ω ∂Q, Slopes (horizonPair G θ ω).2 (2*θ) := horizon_slopes ha hc θ
  have hp := measurable_horizonPair hg θ
  have hD : TightAtInfinity Q D :=
    tight_gap_of_invariant_max (A := fun n ω => (A n ω).1)
      (B := fun n ω => (A n ω).2) hθ hmax
      (continuous_pin.measurable.comp (measurable_snapshot hm hz 0)) hs hV
      hp.fst hp.snd hu hw (fun x => observed_marginal (measurable_observed hm hf) hB he x measurable_fst (fun _ _ e => e.1))
        (fun x => observed_marginal (measurable_observed hm hf) hB he x measurable_snd (fun _ _ e => e.2))
  refine no_tight_gap (Y := fun k ω => heightGap L G θ (tick k) ω 0)
    (Real.toNNReal_pos.mpr (by positivity : 0 < 4*θ)).ne' hD ?_ hCLT
  intro k
  have hcmp := compare_increment (A := A) (B := B) (T := movingSheet L tick (tick_pos k))
    (fun n => .of_forall fun ω => by simp [A,B,observed,frame,pin_apply])
    (fun _ hh => branch_cutoff (A := fun n ω => (A n ω).1)
      (B := fun n ω => (A n ω).2) hD hs hmax hh)
    (fun _ hh => observed_caps hB hu hw hh)
    (sheet_cutoff hσ h hl tick (tick_pos k)) he
  have hmd (n : ℕ) : Measurable (D n) :=
    measurable_offset.comp (measurable_snapPair hm hf n)
  refine tendsto_of_match (fun n => ((hmd _).sub (hmd n)).aemeasurable)
    (fun n => reference_increment hσ h hl hm hg hc ha hi hθ n k) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hcmp tendsto_const_nhds
    (fun n => measure_mono_ae ?_) (fun _ => prob_le_one)
  filter_upwards [ae_of_ae_map hl.aemeasurable hb,ae_of_ae_map hl.aemeasurable hmet] with ω hω hmω
  exact fun eq => (gap_restart hω hmω n k (f ω)).symm.trans eq

/-- Invariance for the fixed point after subtracting the height at the origin. -/
def InvariantPinned (P : ProbabilityMeasure LandscapeField) (μ : Measure CFP) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, HasLaw (fun z : LandscapeField × CFP =>
    pin (step (continuumLandscapeSlab 0 t ht z.1) z.2)) μ (P.toMeasure.prod μ)

set_option maxHeartbeats 800000 in
theorem exclude_V (hp : IsDirectedLandscapeLaw P) (hθ : 0 < θ)
    {μ : Measure CFP} [IsProbabilityMeasure μ] (hv : ∀ᵐ p ∂μ, p ∈ V θ)
    (hi : InvariantPinned P μ) : False := by
  obtain ⟨R,G,hR,hg,hc,ha⟩ := cadlag_horizon_exists
  let W := (LandscapeField × CFP) × (ℝ → PinnedPath)
  let S := (P.toMeasure.prod μ).prod R
  let L : W → LandscapeField := fun z => z.1.1
  let Z : W → CFP := fun z => z.1.2
  let H : W → ℝ → PinnedPath := G ∘ Prod.snd
  have hl : HasLaw L P.toMeasure S :=
    (measurePreserving_fst (ν := μ)).hasLaw.comp measurePreserving_fst.hasLaw
  have hz : HasLaw Z μ S :=
    (measurePreserving_snd (μ := P.toMeasure)).hasLaw.comp measurePreserving_fst.hasLaw
  have hv' : ∀ᵐ z ∂S, Z z ∈ V θ := by
    rw [← hz.map_eq] at hv
    exact ae_of_ae_map hz.aemeasurable hv
  have hH : HorizonLaws S H := by
    intro n d hd
    obtain ⟨ν,hp,hw,h⟩ := ha n d hd
    exact ⟨ν,hp,hw,h.comp measurePreserving_snd.hasLaw⟩
  have hI : IndepFun L H S := indepFun_prod measurable_fst (Measurable.of_eval hg)
  have hG (d : ℝ) : Measurable (fun z => H z d) := (hg d).comp measurable_snd
  have hd (z : W) : IsCadlag (fun d => (H z d).val) := hc _
  obtain ⟨σ,hσ,h⟩ := hp
  have hm : Measurable L := measurable_fst.fst
  have hclt := proposition_4_6 hσ h hl hm hG hd hH
    (hI.comp measurable_forward measurable_id) hθ tick_top tick_pos
  refine exclude_coupled hσ h hl hm hG hd hH hI hθ measurable_fst.snd hv' ?_ hclt
  intro n
  exact ((hi _ (tick_pos n)).comp measurePreserving_fst.hasLaw).identDistrib hz

/-- Proposition 4.8. No invariant pinned law can concentrate on V₀(θ). -/
theorem proposition_4_8 (hp : IsDirectedLandscapeLaw P) (hθ : 0 < θ)
    (μ : ProbabilityMeasure CFP) (hi : InvariantPinned P μ.toMeasure) :
    μ.toMeasure (V₀ θ) ≠ 1 := by
  intro h
  have hv : ∀ᵐ p ∂μ.toMeasure, p ∈ V₀ θ := by
    change μ.toMeasure (V₀ θ)ᶜ = 0
    rw [measure_compl (measurableSet_V₀ θ) (measure_ne_top _ _),measure_univ,h,tsub_self]
  exact exclude_V hp hθ (hv.mono fun _ hω => hω.1) hi

end Shocks
end
