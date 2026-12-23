import Shocks.PalmInvariance
import Shocks.NuFluctuations
import StationaryHorizon.Symmetry

/-! The spatial and temporal identities for the stationary horizon
that enter the crossing-intensity argument. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {G : Ω → ℝ → PinnedPath} {θ t : ℝ}

def pairCoords (θ : ℝ) (Y : CadlagPath C(ℝ,ℝ)) : InitialPair := (Y.val (-θ),Y.val θ)

theorem measurable_pairCoords (θ : ℝ) : Measurable (pairCoords θ) :=
  (measurable_eval (-θ)).prodMk (measurable_eval θ)

theorem nu_spatial (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G) (θ c : ℝ) :
    MeasurePreserving (pairAt c) (nu Q G θ) (nu Q G θ) := by
  have hm : Measurable (pairAt c) :=
    continuous_pairAt.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨Y,_,hy,he⟩ := ha.spatial_stationarity hg hd c
  refine ⟨hm,?_⟩
  unfold nu
  rw [Measure.map_map hm (measurable_horizonPair hg θ)]
  have h : pairAt c ∘ horizonPair G θ = pairCoords θ ∘ Y := by
    funext ω
    apply Prod.ext <;> ext x <;>
      simp only [Function.comp_apply,pairCoords,horizonPair,pairAt,viewAt,
        ContinuousMap.coe_mk,recenter,he,add_comm c x]
  rw [h]
  exact (hy.comp (measurable_pairCoords θ)).map_eq

theorem nu_temporal (hp : IsDirectedLandscapeLaw P)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) (ht : 0 < t) :
    MeasurePreserving (outputPair ht) (P.toMeasure.prod (nu Q G θ)) (nu Q G θ) := by
  let R := P.toMeasure.prod Q
  let L : LandscapeField × Ω → LandscapeField := Prod.fst
  let H : LandscapeField × Ω → ℝ → PinnedPath := G ∘ Prod.snd
  have hl : HasLaw L P.toMeasure R := measurePreserving_fst.hasLaw
  have hm (d : ℝ) : Measurable (fun ω => H ω d) := (hg d).comp measurable_snd
  have hh (ω : LandscapeField × Ω) : IsCadlag (fun d => (H ω d).val) := hd ω.2
  have hH : HorizonLaws R H := lift_horizon P ha
  have hi : IndepFun (forwardSheets ∘ L) H R :=
    indepFun_prod measurable_forward (Measurable.of_eval hg)
  have hf : MeasurePreserving (horizonPair G θ) Q (nu Q G θ) :=
    ⟨measurable_horizonPair hg θ,rfl⟩
  have hF : MeasurePreserving (fun ω : LandscapeField × Ω => (ω.1,horizonPair H θ ω))
      R (P.toMeasure.prod (nu Q G θ)) := (MeasurePreserving.id _).prod hf
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,hσ,h⟩ := hp
  obtain ⟨Y,_,hy,he⟩ := landscape_invariance hσ h hl measurable_fst hm hh hH hi t ht
  have hy' : HasLaw (pairCoords θ ∘ Y) (nu Q G θ) R := by
    have hz : HasLaw (horizonPair H θ) (nu Q G θ) R :=
      hf.hasLaw.comp measurePreserving_snd.hasLaw
    exact ⟨(hy.comp (measurable_pairCoords θ)).aemeasurable_fst,
      (hy.comp (measurable_pairCoords θ)).map_eq.trans hz.map_eq⟩
  refine ⟨measurable_outputPair ht,?_⟩
  rw [← hF.map_eq,Measure.map_map (measurable_outputPair ht) hF.measurable,← hy'.map_eq]
  apply Measure.map_congr
  rw [← hl.map_eq] at hc
  filter_upwards [ae_of_ae_map hl.aemeasurable hc,horizon_mem_X hH hh hθ,he] with ω hb hx hw
  obtain ⟨p,q,hp',hq',_⟩ := hx
  change pinnedUpdate (continuumLandscapeSlab 0 t ht (L ω))
    ((H ω (-θ)).val,(H ω θ).val) = ((Y ω).val (-θ),(Y ω).val θ)
  rw [← hp',← hq']
  apply Prod.ext <;> ext x <;>
    simp only [pinnedUpdate,pairAt,viewAt,evolveBoth,ContinuousMap.coe_mk,
      recenter,zero_add,slabUpdate_eq hb ht,hw]
  · rw [hp']; rfl
  · rw [hq']; rfl

theorem nu_shockIntensity_invariant (hp : IsDirectedLandscapeLaw P)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws Q G)
    (hθ : 0 < θ) (ht : 0 < t) :
    ((slabLawAt P ht).prod (shockIntensity (nu Q G θ))).map (Function.uncurry evolveFrame) =
      shockIntensity (nu Q G θ) := by
  have : IsProbabilityMeasure (nu Q G θ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_horizonPair hg θ).aemeasurable).mpr inferInstance
  exact shockIntensity_invariant hp ht hθ (nu_ordered hg hd ha hθ)
    (nu_spatial hg hd ha θ) (nu_temporal hp hg hd ha hθ ht)

end Shocks
end
