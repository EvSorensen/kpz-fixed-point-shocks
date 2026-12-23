import Shocks.RadialObservation
import Shocks.CrossingLaw

/-! Pass from sampling a marked pair to sampling only its maximum.
The two endpoints and the height profile recentered at the right endpoint
are observed jointly from one slab and one initial path. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

def shockObservation (θ : ℝ) (z : Sheet × C(ℝ,ℝ)) :=
  let q := observeFronts θ z
  (q,viewAt q.2 (slabUpdate z.1 z.2))

theorem measurable_shockObservation (θ : ℝ) : Measurable (shockObservation θ) :=
  (measurable_observeFronts θ).prodMk
    (continuous_viewAt.measurable.comp ((measurable_observeFronts θ).snd.prodMk
      measurable_slabUpdate))

variable {P : ProbabilityMeasure LandscapeField} {θ t : ℝ} {ρ : Measure C(ℝ,ℝ)}
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {L : Ω → LandscapeField} {F : Ω → C(ℝ,ℝ)}

def SingleStationary (L : Ω → LandscapeField) (F : Ω → C(ℝ,ℝ))
    (Q : Measure Ω) (ρ : Measure C(ℝ,ℝ)) (t : ℝ) : Prop :=
  let b := fun ω => rightInterface (landscapeValue (L ω)) 0 t 0 (F ω)
  (∀ᵐ ω ∂Q, leftInterface (landscapeValue (L ω)) 0 t 0 (F ω) = b ω) ∧
  ∃ H : Ω → C(ℝ,ℝ), HasLaw H ρ Q ∧
    ∀ᵐ ω ∂Q, ∀ x, recenter (b ω) (flow (landscapeValue (L ω)) 0 t (F ω)) x = H ω x

theorem singleStationary_iff (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hθ : 0 < θ) (ht : 0 < t)
    (hf : HasLaw F ρ Q) (hi : IndepFun (forwardSheets ∘ L) F Q)
    (hv : ∀ᵐ f ∂ρ, f ∈ path '' V₀ θ) :
    SingleStationary L F Q ρ t ↔
      let ν := ((slabLawAt P ht).prod ρ).map (shockObservation θ)
      (∀ᵐ z ∂ν, z.1.1 = z.1.2) ∧ ν.map Prod.snd = ρ := by
  let T := continuumLandscapeSlab 0 t ht ∘ L
  let Z := fun ω => shockObservation θ (T ω,F ω)
  let ν := ((slabLawAt P ht).prod ρ).map (shockObservation θ)
  have hs : HasLaw T (slabLawAt P ht) Q :=
    (hasLaw_map (P := P.toMeasure) (measurable_slab ht).aemeasurable).comp hl
  have hind : IndepFun T F Q :=
    hi.comp (measurable_pi_apply (⟨t,ht⟩ : Ioi (0:ℝ))) measurable_id
  have hz : HasLaw Z ν Q :=
    (hasLaw_map (measurable_shockObservation θ).aemeasurable).comp (hind.hasLaw_prod hs hf)
  have hZ : HasLaw (Prod.snd ∘ Z) (ν.map Prod.snd) Q :=
    (hasLaw_map measurable_snd.aemeasurable).comp hz
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,hσ,h⟩ := hp
  rw [← hl.map_eq] at hc
  rw [← hf.map_eq] at hv
  have he : ∀ᵐ ω ∂Q, (Z ω).1 = fronts (L ω) t (F ω) ∧
      ∀ x, (Z ω).2 x = recenter (fronts (L ω) t (F ω)).2
        (flow (landscapeValue (L ω)) 0 t (F ω)) x := by
    filter_upwards [ae_of_ae_map hl.aemeasurable hc,landscape_quadrangle hσ h hl,
      ae_of_ae_map hf.aemeasurable hv] with ω hb ho hx
    obtain ⟨p,hp',hh⟩ := hx
    simp only [Z,T,Function.comp_apply,shockObservation,observeFronts_eq hθ ht hb ho
      (show path p ∈ path '' V₀ θ from ⟨p,hp',rfl⟩),← hh,viewAt,ContinuousMap.coe_mk,
      recenter,slabUpdate_eq hb ht,forall_const,true_and]
  have hm : (∀ᵐ z ∂ν, z.1.1 = z.1.2) ↔ ∀ᵐ ω ∂Q, (Z ω).1.1 = (Z ω).1.2 := by
    rw [← hz.map_eq,ae_map_iff hz.aemeasurable
      (measurableSet_eq_fun measurable_fst.fst measurable_fst.snd)]
  constructor
  · rintro ⟨h₁,H,hH,h₂⟩
    refine ⟨hm.mpr ?_,?_⟩
    · filter_upwards [he,h₁] with ω hw hω
      rw [hw.1]
      exact hω
    · refine hZ.map_eq.symm.trans (Eq.trans (Measure.map_congr ?_) hH.map_eq)
      filter_upwards [he,h₂] with ω hw hω
      exact ContinuousMap.ext fun x => (hw.2 x).trans (hω x)
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,Prod.snd ∘ Z,⟨hZ.aemeasurable,hZ.map_eq.trans h₂⟩,?_⟩
    · filter_upwards [he,hm.mp h₁] with ω hw hω
      rw [hw.1] at hω
      exact hω
    · exact he.mono fun ω hw x => (hw.2 x).symm

theorem maxPath_mem {z : InitialPair} (hz : z ∈ orderedPairs θ) :
    maxPath z ∈ path '' V₀ θ := by
  obtain ⟨⟨p,q⟩,⟨⟨⟨hp,hq⟩,hm⟩,hp₀,hq₀⟩,rfl⟩ := hz
  have hp' : path p 0 = 0 := hp₀
  have hq' : path q 0 = 0 := hq₀
  refine ⟨joinProfiles (p,q),⟨?_,?_⟩,rfl⟩
  · intro l hl
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · apply (hq atTop (by simp)).congr'
      filter_upwards [eventually_ge_atTop 0] with x hx
      have he : path q 0 - path p 0 ≤ path q x - path p x := hm hx
      rw [joinProfiles_apply,max_eq_right (show path p x ≤ path q x by linarith),
        abs_of_nonneg hx]
    · have hh := (hp atBot (by simp)).neg
      rw [neg_neg] at hh
      apply hh.congr'
      filter_upwards [eventually_le_atBot 0] with x hx
      have he : path q x - path p x ≤ path q 0 - path p 0 := hm hx
      rw [joinProfiles_apply,max_eq_left (show path q x ≤ path p x by linarith),
        abs_of_nonpos hx,div_neg]
  · change path (joinProfiles (p,q)) 0 = 0
    rw [joinProfiles_apply,hp',hq',max_self]

theorem stationary_of_crossingLaw (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hθ : 0 < θ) (ht : 0 < t)
    (hf : HasLaw F ρ Q) (hi : IndepFun (forwardSheets ∘ L) F Q)
    {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
    {G : Ξ → ℝ → PinnedPath} (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (ha : HorizonLaws R G)
    (he : (crossingLaw θ (nu R G θ)).map maxPath = ρ) :
    SingleStationary L F Q ρ t := by
  let μ := crossingLaw θ (nu R G θ)
  have : IsProbabilityMeasure μ := crossingLaw_probability hg hd ha hθ
  have hv : ∀ᵐ f ∂ρ, f ∈ path '' V₀ θ := by
    rw [← he]
    refine (ae_map_iff measurable_maxPath.aemeasurable
      (path_embedding.measurableSet_image.mpr (measurableSet_V₀ θ))).mpr ?_
    exact (crossingLaw_support hg hd ha hθ).mono fun z h => maxPath_mem h.1
  let S := P.toMeasure.prod μ
  have hL : HasLaw Prod.fst P.toMeasure S := measurePreserving_fst.hasLaw
  have hF : HasLaw Prod.snd μ S := measurePreserving_snd.hasLaw
  have hI : IndepFun (forwardSheets ∘ Prod.fst) Prod.snd S :=
    indepFun_prod measurable_forward measurable_id
  have hw := crossingLaw_stationary hp hg hd ha hθ ht hL hF hI
  rw [he] at hw
  have hM : HasLaw (maxPath ∘ Prod.snd) ρ S :=
    (show MeasurePreserving maxPath μ ρ from ⟨measurable_maxPath,he⟩).hasLaw.comp hF
  have hI' : IndepFun (forwardSheets ∘ Prod.fst) (maxPath ∘ Prod.snd) S :=
    indepFun_prod measurable_forward measurable_maxPath
  exact (singleStationary_iff hp hl hθ ht hf hi hv).mpr
    ((singleStationary_iff hp hL hθ ht hM hI' hv).mp hw)

end Shocks
end
