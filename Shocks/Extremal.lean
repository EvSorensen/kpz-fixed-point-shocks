import Shocks.Classification

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath} {θ : ℝ}


local instance : Nonempty CFP := ⟨constantProfile 0⟩

/-- Brownian path law in the normalization of Theorem 1.3. -/
def BrownianLaw (μ : Measure CFP) (d : ℝ) :=
  is_two_sided_brownian_with_drift path μ 2 (2*d)

/-- Extremality among invariant probabilities under nontrivial convex mixtures. -/
def ExtremalPinned (P : ProbabilityMeasure LandscapeField) (μ : Measure CFP) : Prop :=
  InvariantPinned P μ ∧ ∀ ν ρ : ProbabilityMeasure CFP,
    InvariantPinned P ν.toMeasure → InvariantPinned P ρ.toMeasure →
    ∀ r s : ℝ≥0∞, 0 < r → 0 < s → r+s = 1 →
      μ = r • ν.toMeasure + s • ρ.toMeasure → ν.toMeasure = μ ∧ ρ.toMeasure = μ

variable {μ : Measure CFP} {d : ℝ}

theorem BrownianLaw.unique {ν : Measure CFP}
    (h : BrownianLaw μ d) (h' : BrownianLaw ν d) : μ = ν :=
  path_embedding.map_injective
    (identDistrib_two_sided_brownian_with_drift_provider μ ν _ _ _ _ h h').map_eq

theorem BrownianLaw.slopes (h : BrownianLaw μ d) :
    ∀ᵐ p ∂μ, Slopes (path p) (2*d) := by
  obtain ⟨R,G,_,_,hc,ha⟩ := cadlag_horizon_exists
  have he := identDistrib_two_sided_brownian_with_drift_provider R μ _ _ _ _
    (ha.fixed_direction hc d).2 h
  have hs : ∀ᵐ p ∂μ, path p ∈ path '' {p | Slopes (path p) (2*d)} := by
    apply he.ae_mem_snd (path_embedding.measurableSet_image.mpr (measurableSet_tails id (2*d)))
    filter_upwards [horizon_slopes ha hc d] with ω hw
    exact ⟨pack (G ω d).val (hw.admissible (G ω d).val.continuous),hw,rfl⟩
  filter_upwards [hs] with p hp
  obtain ⟨q,hq,heq⟩ := hp
  exact path_injective heq ▸ hq

theorem BrownianLaw.eq_of_ac {ν : Measure CFP} [IsProbabilityMeasure ν]
    (h : BrownianLaw μ d) (hp : IsDirectedLandscapeLaw P)
    (hi : InvariantPinned P ν) (hac : ν ≪ μ) : ν = μ := by
  apply BrownianLaw.unique _ h
  apply hi.brownian hp
  have hs : ∀ᵐ p ∂ν, Slopes (path p) (2*d) := hac.ae_le h.slopes
  exact hs.mono fun p hw => ⟨hw.toUC (path p).continuous,hw.drift⟩

set_option maxHeartbeats 800000 in
theorem BrownianLaw.invariant (h : BrownianLaw μ d) (hp : IsDirectedLandscapeLaw P) :
    InvariantPinned P μ := by
  obtain ⟨R,G,_,hg,hc,ha⟩ := cadlag_horizon_exists
  let S := P.toMeasure.prod R
  let L : LandscapeField × (ℝ → PinnedPath) → LandscapeField := Prod.fst
  let H : LandscapeField × (ℝ → PinnedPath) → ℝ → PinnedPath := G ∘ Prod.snd
  have hl : HasLaw L P.toMeasure S := measurePreserving_fst.hasLaw
  have hG (u : ℝ) : Measurable (fun z => H z u) := (hg u).comp measurable_snd
  have hd (z : LandscapeField × (ℝ → PinnedPath)) : IsCadlag (fun u => (H z u).val) := hc _
  have hH : HorizonLaws S H := lift_horizon P ha
  have hi : IndepFun L H S := indepFun_prod measurable_id (Measurable.of_eval hg)
  let F := fun z => path_embedding.invFun (H z d).val
  have he := identDistrib_two_sided_brownian_with_drift_provider S μ _ _ _ _
    (hH.fixed_direction hd d).2 h
  have hF : HasLaw F μ S := by
    have he' := he.comp path_embedding.measurable_invFun
    have hid : path_embedding.invFun ∘ path = id := funext path_embedding.leftInverse_invFun
    rw [hid] at he'
    exact he'.symm.hasLaw (MeasurePreserving.id μ).hasLaw
  have hpath : ∀ᵐ z ∂S, path (F z) = (H z d).val := by
    filter_upwards [horizon_slopes hH hd d] with z hz
    let q := pack (H z d).val (hz.admissible (H z d).val.continuous)
    exact congrArg path (path_embedding.leftInverse_invFun q)
  have hiF : IndepFun L F S :=
    hi.comp measurable_id (path_embedding.measurable_invFun.comp
      (measurable_subtype_coe.comp (measurable_pi_apply _)))
  intro t ht
  let T := fun z : LandscapeField × CFP => pin (step (continuumLandscapeSlab 0 t ht z.1) z.2)
  have hm : Measurable T := by
    have m := measurable_step.comp (((measurable_slab ht).comp
      (show Measurable (fun z : LandscapeField × CFP => z.1) from measurable_fst)).prodMk
        measurable_snd)
    exact continuous_pin.measurable.comp m
  let X := fun z => T (L z,F z)
  have hX : HasLaw X ((P.toMeasure.prod μ).map T) S :=
    (hasLaw_map hm.aemeasurable).comp (hiF.hasLaw_prod hl hF)
  refine ⟨hm.aemeasurable, path_embedding.map_injective ?_⟩
  change ((P.toMeasure.prod μ).map T).map path = μ.map path
  have hpx := (hasLaw_map (P := (P.toMeasure.prod μ).map T)
    continuous_path.measurable.aemeasurable).comp hX
  rw [← hpx.map_eq,← he.map_eq]
  obtain ⟨C,_,hb⟩ := landscape_parabolic_bound hp
  rw [← hl.map_eq] at hb
  obtain ⟨σ,hσ,hL⟩ := hp
  obtain ⟨Y,_,hy,hy'⟩ := landscape_invariance hσ hL hl measurable_fst hG hd hH
    (hi.comp measurable_forward measurable_id) t ht
  refine Eq.trans (Measure.map_congr ?_) (hy.comp (measurable_eval d)).map_eq
  filter_upwards [ae_of_ae_map hl.aemeasurable hb,hpath,hy'] with z hz hw hz'
  ext x
  simp only [Function.comp_apply,X,T,pin_apply,step_eq hz ht]
  change flow (landscapeValue (L z)) 0 t (path (F z)) x -
    flow (landscapeValue (L z)) 0 t (path (F z)) 0 = (Y z).val d x
  rw [hw]
  exact (hz' d x).symm

theorem BrownianLaw.extremal (h : BrownianLaw μ d) (hp : IsDirectedLandscapeLaw P) :
    ExtremalPinned P μ := by
  refine ⟨h.invariant hp,?_⟩
  intro ν ρ hν hρ r s hr hs _ he
  have hac : ν.toMeasure ≪ μ ∧ ρ.toMeasure ≪ μ := by
    rw [he]
    constructor
    · intro A hA
      rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul] at hA
      exact (mul_eq_zero.mp (add_eq_zero.mp hA).1).resolve_left hr.ne'
    · intro A hA
      rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul] at hA
      exact (mul_eq_zero.mp (add_eq_zero.mp hA).2).resolve_left hs.ne'
  exact ⟨h.eq_of_ac hp hν hac.1,h.eq_of_ac hp hρ hac.2⟩

theorem brownianLaw_exists (d : ℝ) : ∃ ν : ProbabilityMeasure CFP, BrownianLaw ν.toMeasure d := by
  obtain ⟨R,G,_,hg,hc,ha⟩ := cadlag_horizon_exists
  let F := fun z => path_embedding.invFun (G z d).val
  have hm : Measurable F := path_embedding.measurable_invFun.comp
    (measurable_subtype_coe.comp (hg d))
  have hν : IsProbabilityMeasure (R.map F) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨⟨R.map F,hν⟩,?_⟩
  have he : IdentDistrib (fun z => (G z d).val) path R (R.map F) := by
    refine ⟨(measurable_subtype_coe.comp (hg d)).aemeasurable,
      continuous_path.measurable.aemeasurable,?_⟩
    rw [Measure.map_map continuous_path.measurable hm]
    apply Measure.map_congr
    filter_upwards [horizon_slopes ha hc d] with z hz
    let p := pack (G z d).val (hz.admissible (G z d).val.continuous)
    exact (congrArg path (path_embedding.leftInverse_invFun p)).symm
  exact brownian_drift_of_identDistrib (ha.fixed_direction hc d).2 he

/-- Theorem 1.3 reduced to the assertion of Proposition 4.4. -/
theorem classification_of_fixed_slopes [IsProbabilityMeasure μ] (hp : IsDirectedLandscapeLaw P)
    (hs : ExtremalPinned P μ → ∃ a b, a ≤ b ∧ ∀ᵐ p ∂μ, EndSlopes p a b) :
    ExtremalPinned P μ ↔ ∃ d, BrownianLaw μ d := by
  constructor
  · intro h
    obtain ⟨a,b,hab,he⟩ := hs h
    exact ⟨_,brownian_of_endSlopes hp h.1 hab he⟩
  · rintro ⟨d,h⟩
    exact h.extremal hp

end Shocks
end
