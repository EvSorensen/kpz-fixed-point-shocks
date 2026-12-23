import Shocks.RadialObservation

/-! Diffusive shock fluctuations from the Brownian radial profile. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology Real
open scoped NNReal

noncomputable section
namespace Shocks

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Measure Ω'} [IsProbabilityMeasure R]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {F : Ω → C(ℝ,ℝ)} {B : Ω' → FourPaths}

/-- Transfer a pathwise limit along a coupling that can change at every time. -/
theorem coupled_normal_limit {X : ι → Ω' → ℝ} {Y : ι → Ω → ℝ} {Z : Ω' → ℝ}
    {v : ℝ≥0} {l : Filter ι} [l.IsCountablyGenerated]
    (he : ∀ i, IdentDistrib (X i) (Y i) R Q)
    (hz : HasLaw Z (gaussianReal 0 v) R)
    (ht : ∀ᵐ ω ∂ R, Tendsto (fun i => X i ω) l (𝓝 (Z ω))) :
    TendstoInDistribution Y l id (fun _ => Q) (gaussianReal 0 v) := by
  have hh := tendstoInDistribution_of_ae_tendsto (X := X) (l := l)
    (fun i => (he i).aemeasurable_fst) hz.aemeasurable ht
  apply transfer_distribution _ he
  refine ⟨hh.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
  have hd := hh.tendsto
  have heq : (⟨R.map Z,by rw [hz.map_eq]; infer_instance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 v).map id,inferInstance⟩ :=
    Subtype.ext (hz.map_eq.trans Measure.map_id.symm)
  rw [heq] at hd
  exact hd

theorem BrownianInputs.support (hb : BrownianInputs R B) {θ : ℝ} (hθ : 0 < θ)
    (hm : AEMeasurable (radialPath θ ∘ B) R) :
    ∀ᵐ f ∂ R.map (radialPath θ ∘ B), f ∈ path '' V₀ θ := by
  refine (ae_map_iff hm (path_embedding.measurableSet_image.mpr (measurableSet_V₀ θ))).mpr ?_
  filter_upwards [hb.slopes,hb.pinned] with ω hs hz
  exact radial_in_V hθ hs hz

/-- Theorem 1.4(i). The initial profile need only have the radial law
and be independent of the forward landscape. The Brownian representation
can be on a different probability space. -/
theorem theorem_1_4_i (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    {θ : ℝ} (hθ : 0 < θ) (hb : BrownianInputs R B)
    (hf : IdentDistrib F (radialPath θ ∘ B) Q R)
    (hi : IndepFun (forwardSheets ∘ L) F Q)
    {T : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hT : Tendsto T l atTop) (ht : ∀ i, 0 < T i) :
    TendstoInDistribution
      (fun i ω => rightInterface (landscapeValue (L ω)) 0 (T i) 0 (F ω) / √(T i))
      l id (fun _ => Q) (gaussianReal 0 ((4*θ)⁻¹).toNNReal) := by
  let S := P.toMeasure.prod R
  let L' : LandscapeField × Ω' → LandscapeField := Prod.fst
  let Z := fun z : LandscapeField × Ω' => intercept (B z.2) θ
  let ν := R.map (radialPath θ ∘ B)
  let D := fun i => radialPath θ ∘ scaleInputs (T i) ∘ B
  let X := fun i (z : LandscapeField × Ω') => (fronts z.1 (T i) (D i z.2)).2 / √(T i)
  have hl' : HasLaw L' P.toMeasure S := measurePreserving_fst.hasLaw
  have hz : HasLaw Z (gaussianReal 0 ((4*θ)⁻¹).toNNReal) S :=
    (hb.intercept_law hθ).comp measurePreserving_snd.hasLaw
  have hv := hb.support hθ hf.aemeasurable_snd
  have hf' : HasLaw F ν Q := ⟨hf.aemeasurable_fst,hf.map_eq⟩
  refine coupled_normal_limit (X := X) ?_ hz ?_
  · intro i
    have hd := (hb.scaling (ht i)).comp (measurable_radialPath θ)
    have hm : AEMeasurable (D i) R := hd.aemeasurable_fst
    have hd' : HasLaw (D i) ν R := ⟨hm,hd.map_eq⟩
    have hs : HasLaw (D i ∘ Prod.snd) ν S := hd'.comp measurePreserving_snd.hasLaw
    have hind : IndepFun (forwardSheets ∘ L') (D i ∘ Prod.snd) S := by
      apply (indepFun_prod measurable_forward hm.measurable_mk).congr .rfl
      exact measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp hm.ae_eq_mk.symm
    exact ((fronts_law hp hl' hθ (ht i) hs hind hv).identDistrib
      (fronts_law hp hl hθ (ht i) hf' hi hv)).comp (measurable_snd.div_const _)
  · obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
    obtain ⟨σ,hσ,h⟩ := hp
    have hs : ∀ᵐ z ∂S, ∀ i, Slopes (B z.2 i) 0 :=
      measurePreserving_snd.quasiMeasurePreserving.ae hb.slopes
    rw [← hl'.map_eq] at hc
    filter_upwards [hs,ae_of_ae_map hl'.aemeasurable hc,landscape_quadrangle hσ h hl']
      with z hB hC ho
    change Tendsto (fun i => rightInterface (landscapeValue z.1) 0 (T i) 0
      (radialData (scaleInputs (T i) (B z.2)) θ) / √(T i)) l (𝓝 (intercept (B z.2) θ))
    simp only [radialData_scaled]
    exact (radial_fronts hC ho (landscape_slice_continuous _ _) hθ hB).2.comp hT

end Shocks
end
