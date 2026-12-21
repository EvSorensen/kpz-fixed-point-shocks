import Shocks.PairObservation
import Shocks.JointFluctuations

/-! Transfer the stationary-horizon result to arbitrary pairs with law νθ. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped NNReal

noncomputable section
namespace Shocks

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Measure Ω'} [IsProbabilityMeasure R]
    {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {F : Ω → InitialPair} {G : Ω' → ℝ → PinnedPath}

def horizonPair (G : Ω' → ℝ → PinnedPath) (θ : ℝ) (ω : Ω') : InitialPair :=
  ((G ω (-θ)).val,(G ω θ).val)

/-- The measure νθ from Definition 2.9 on pairs of continuous functions. -/
def nu (R : Measure Ω') (G : Ω' → ℝ → PinnedPath) (θ : ℝ) := R.map (horizonPair G θ)

theorem measurable_horizonPair (hg : ∀ d, Measurable (fun ω => G ω d)) (θ : ℝ) :
    Measurable (horizonPair G θ) :=
  (measurable_subtype_coe.comp (hg (-θ))).prodMk (measurable_subtype_coe.comp (hg θ))

theorem nu_ordered (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws R G)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ f ∂nu R G θ, f ∈ orderedPairs θ := by
  refine (ae_map_iff (measurable_horizonPair hg θ).aemeasurable
    (measurableSet_orderedPairs θ)).mpr ?_
  filter_upwards [horizon_mem_X ha hd hθ] with ω hω
  obtain ⟨p,q,hp,hq,hx⟩ := hω
  exact ⟨(p,q),hx,Prod.ext hp hq⟩

/-- At a fixed time only one slab and the initial pair are needed. -/
theorem observation_law {σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) {μ : Measure InitialPair} (hf : HasLaw F μ Q)
    (hi : IndepFun (forwardSheets ∘ L) F Q)
    {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (hx : ∀ᵐ f ∂μ, f ∈ orderedPairs θ) :
    HasLaw (fun ω => pairObservation (L ω) (F ω) t)
      (((P.toMeasure.map (continuumLandscapeSlab 0 t ht)).prod μ).map observe) Q := by
  have hind : IndepFun (continuumLandscapeSlab 0 t ht ∘ L) F Q :=
    hi.comp (measurable_pi_apply (⟨t,ht⟩ : Ioi (0:ℝ))) measurable_id
  have hu := (hasLaw_map (P := P.toMeasure) (measurable_slab ht).aemeasurable).comp hl
  have hv := hind.hasLaw_prod hu hf
  have hw := (hasLaw_map (P := (P.toMeasure.map (continuumLandscapeSlab 0 t ht)).prod μ)
    measurable_observe.aemeasurable).comp hv
  apply hw.congr
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  rw [← hl.map_eq] at hc
  rw [← hf.map_eq] at hx
  filter_upwards [ae_of_ae_map hl.aemeasurable hc,landscape_quadrangle hσ h hl,
    ae_of_ae_map hf.aemeasurable hx] with ω hb ho hx'
  exact (observe_eq hθ ht hb ho hx').symm

theorem measurable_forward : Measurable forwardSheets :=
  Measurable.of_eval fun t => measurable_slab t.2

theorem lift_horizon (P : ProbabilityMeasure LandscapeField) (ha : HorizonLaws R G) :
    HorizonLaws (P.toMeasure.prod R) (G ∘ Prod.snd) := by
  intro n d hd
  obtain ⟨ν,hp,hw,h⟩ := ha n d hd
  exact ⟨ν,hp,hw,h.comp measurePreserving_snd.hasLaw⟩

theorem transfer_distribution {l : Filter ι} {Y : ι → Ω → ℝ} {X : ι → Ω' → ℝ}
    {v : ℝ≥0} (hx : TendstoInDistribution X l id (fun _ => R) (gaussianReal 0 v))
    (he : ∀ i, IdentDistrib (X i) (Y i) R Q) :
    TendstoInDistribution Y l id (fun _ => Q) (gaussianReal 0 v) := by
  refine ⟨fun i => (he i).aemeasurable_snd,measurable_id.aemeasurable,?_⟩
  exact hx.tendsto.congr fun i => Subtype.ext (he i).map_eq

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure R] in
theorem transfer_width {l : Filter ι} {Y : ι → Ω → ℝ} {X : ι → Ω' → ℝ}
    (hx : TendstoInMeasure R X l 0) (he : ∀ i, IdentDistrib (X i) (Y i) R Q) :
    TendstoInMeasure Q Y l 0 := by
  rw [tendstoInMeasure_iff_dist] at hx ⊢
  intro r hr
  exact (hx r hr).congr fun i => (he i).measure_mem_eq
    (show MeasurableSet {x : ℝ | r ≤ dist x 0} from
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet)

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped NNReal

noncomputable section
namespace Shocks

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Measure Ω'} [IsProbabilityMeasure R]
    {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {F : Ω → InitialPair} {G : Ω' → ℝ → PinnedPath}

/-- Proposition 4.6 and Theorem 1.4(iii) for any initial pair of law νθ
independent of the forward slabs. The horizon defining νθ can live on a
different probability space and need not be coupled to the given pair. -/
theorem nu_fluctuations (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws R G)
    {θ : ℝ} (hθ : 0 < θ) (hf : HasLaw F (nu R G θ) Q)
    (hi : IndepFun (forwardSheets ∘ L) F Q)
    {T : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hT : Tendsto T l atTop) (ht : ∀ i, 0 < T i) :
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * pairHeight (L ω) (F ω) (T i) 0)
      l id (fun _ => Q) (gaussianReal 0 (4*θ).toNNReal) ∧
    TendstoInMeasure Q (fun i ω => (Real.sqrt (T i))⁻¹ *
      (pairRight (L ω) (F ω) (T i) - pairLeft (L ω) (F ω) (T i))) l 0 ∧
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * pairRight (L ω) (F ω) (T i))
      l id (fun _ => Q) (gaussianReal 0 ((4*θ)⁻¹).toNNReal) ∧
    TendstoInDistribution (fun i ω => (Real.sqrt (T i))⁻¹ * pairLeft (L ω) (F ω) (T i))
      l id (fun _ => Q) (gaussianReal 0 ((4*θ)⁻¹).toNNReal) := by
  let S := P.toMeasure.prod R
  let L' : LandscapeField × Ω' → LandscapeField := Prod.fst
  let G' : LandscapeField × Ω' → ℝ → PinnedPath := G ∘ Prod.snd
  have hl' : HasLaw L' P.toMeasure S := measurePreserving_fst.hasLaw
  have hg' (d : ℝ) : Measurable (fun ω => G' ω d) := (hg d).comp measurable_snd
  have hd' (ω : LandscapeField × Ω') : IsCadlag (fun d => (G' ω d).val) := hd ω.2
  have ha' : HorizonLaws S G' := lift_horizon P ha
  have hi' : IndepFun (forwardSheets ∘ L') G' S :=
    indepFun_prod measurable_forward (Measurable.of_eval hg)
  have hf' : HasLaw (horizonPair G' θ) (nu R G θ) S :=
    (hasLaw_map (P := R) (measurable_horizonPair hg θ).aemeasurable).comp
      measurePreserving_snd.hasLaw
  have hind : IndepFun (forwardSheets ∘ L') (horizonPair G' θ) S :=
    indepFun_prod measurable_forward (measurable_horizonPair hg θ)
  obtain ⟨hw,hr,hle⟩ := theorem_1_4_iii hp hl' measurable_fst hg' hd' ha' hi' hθ hT ht
  obtain ⟨σ,hσ,h⟩ := hp
  have hv := proposition_4_6 hσ h hl' measurable_fst hg' hd' ha' hi' hθ hT ht
  have hx := nu_ordered hg hd ha hθ
  have he (i : ι) :=
    (observation_law hσ h hl' hf' hind hθ (ht i) hx).identDistrib
      (observation_law hσ h hl hf hi hθ (ht i) hx)
  refine ⟨transfer_distribution hv ?_,transfer_width hw ?_,
    transfer_distribution hr ?_,transfer_distribution hle ?_⟩
  · intro i
    exact (he i).comp (show Measurable (fun z : ℝ × ℝ × ℝ => (Real.sqrt (T i))⁻¹ * z.1)
      from measurable_const.mul measurable_fst)
  · intro i
    exact (he i).comp (show Measurable (fun z : ℝ × ℝ × ℝ =>
      (Real.sqrt (T i))⁻¹ * (z.2.2 - z.2.1)) from
        measurable_const.mul (measurable_snd.snd.sub measurable_snd.fst))
  · intro i
    exact (he i).comp (show Measurable (fun z : ℝ × ℝ × ℝ => (Real.sqrt (T i))⁻¹ * z.2.2)
      from measurable_const.mul measurable_snd.snd)
  · intro i
    exact (he i).comp (show Measurable (fun z : ℝ × ℝ × ℝ => (Real.sqrt (T i))⁻¹ * z.2.1)
      from measurable_const.mul measurable_snd.fst)

end Shocks
end
