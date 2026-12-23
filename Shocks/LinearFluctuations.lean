import Shocks.LinearScaling
import Shocks.Cone

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}

/-- Lemma 5.7. The two tilted evolutions may use the same landscape. -/
theorem lemma_5_7 (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    {l : Filter ι} {T : ι → ℝ} (ht : ∀ i, 0 < T i) (hT : Tendsto T l atTop)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    TendstoInMeasure Q (fun i ω => ((T i)^((1:ℝ)/3))⁻¹ *
      envelope (4*θ) ε (difference (landscapeValue (L ω))
        (linearProfile (-θ)) (linearProfile θ) (T i))) l 0 := by
  obtain ⟨σ,hσ,h⟩ := hp
  let μ := σ.toMeasure.map flat
  have : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = σ.toMeasure.map flat from rfl,Measure.map_apply measurable_flat MeasurableSet.univ]
    simp
  have hs : ∀ᵐ p ∂μ, Slopes (path p) 0 :=
    (ae_map_iff measurable_flat.aemeasurable (measurableSet_tails id 0)).mpr (flat_slopes hσ h)
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨b,hb⟩ := cone_tail hs (show 0 < r/3 by positivity) (ENNReal.half_pos hδ.ne')
  have hq := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hT).const_mul_atTop
    (show 0 < ε/2 by positivity)
  filter_upwards [hq.eventually (eventually_ge_atTop (b:ℝ))] with i hi
  obtain ⟨F,hF,hf⟩ := linear_scaling hσ h hl (-θ) (ht i)
  obtain ⟨G,hG,hg⟩ := linear_scaling hσ h hl θ (ht i)
  have bound (U : Ω → CFP) (hu : HasLaw U μ Q) :
      Q {ω | U ω ∉ cone (r/3) b} ≤ δ/2 := by
    exact (hu.measure_eq (p := fun p => p ∉ cone (r/3) b)
      (closed_cone _ _).measurableSet.compl).trans_le hb.le
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (bound F hF) (bound G hG)).trans_eq (ENNReal.add_halves δ)))
  have hpos : 0 < (T i)^((1:ℝ)/3) := Real.rpow_pos_of_pos (ht i) _
  filter_upwards [hf,hg] with ω h₁ h₂
  intro hbad
  by_contra hn
  have hx : F ω ∈ cone (r/3) b := Classical.byContradiction fun h' => hn (Or.inl h')
  have hy : G ω ∈ cone (r/3) b := Classical.byContradiction fun h' => hn (Or.inr h')
  have hw := gap_cone hpos (rescale_cone hpos hi hx h₁) (rescale_cone hpos hi hy h₂)
  exact (show 2*(r/3) < r by linarith).not_ge (le_trans hbad hw)


/-- The deterministic-slope case of Theorem 1.4 reduces to the height
limit in Proposition 5.6. -/
theorem linear_interface_limit [IsProbabilityMeasure Q] {Ω' : Type*}
    [MeasurableSpace Ω'] {R : Measure Ω'} [IsProbabilityMeasure R]
    (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    {l : Filter ι} [l.IsCountablyGenerated] {T : ι → ℝ}
    (ht : ∀ i, 0 < T i) (hT : Tendsto T l atTop)
    {θ : ℝ} (hθ : 0 < θ) {Z : Ω' → ℝ}
    (hh : TendstoInDistribution (fun i ω => ((T i)^((1:ℝ)/3))⁻¹ *
      difference (landscapeValue (L ω)) (linearProfile (-θ)) (linearProfile θ) (T i) 0)
        l Z (fun _ => Q) R) :
    let u := fun i ω => upperFront (landscapeValue (L ω)) (linearProfile (-θ))
      (linearProfile θ) (T i)
    let v := fun i ω => lowerFront (landscapeValue (L ω)) (linearProfile (-θ))
      (linearProfile θ) (T i)
    let c := fun i => ((T i)^((1:ℝ)/3))⁻¹
    TendstoInMeasure Q (fun i ω => c i * (u i ω - v i ω)) l 0 ∧
    TendstoInDistribution (fun i ω => c i * u i ω) l (fun ω => -(Z ω)/(4*θ)) (fun _ => Q) R ∧
    TendstoInDistribution (fun i ω => c i * v i ω) l (fun ω => -(Z ω)/(4*θ)) (fun _ => Q) R := by
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  rw [← hl.map_eq] at hc
  have hb := ae_of_ae_map hl.aemeasurable hc
  refine interface_limit (L := landscapeValue ∘ L) (p := fun _ => linearProfile (-θ))
    (q := fun _ => linearProfile θ) (c := fun i => ((T i)^((1:ℝ)/3))⁻¹)
    hθ ht (.of_forall fun i => (inv_pos.mpr (Real.rpow_pos_of_pos (ht i) _)).le) ?_ ?_ hh
    (fun _ hε _ => lemma_5_7 hp hl ht hT θ hε)
  · obtain ⟨σ,hσ,h⟩ := hp
    filter_upwards [hb,landscape_quadrangle hσ h hl] with ω hw ho
    exact ⟨⟨_,hw⟩,landscape_slice_continuous _ _,ho,linear_X hθ⟩
  · intro i x
    have hm (p : CFP) : AEMeasurable (fun ω =>
        flow (landscapeValue (L ω)) 0 (T i) (path p) x) Q := by
      have ha := ((measurable_score_sup (ht i) x).comp
        (show Measurable (fun g : LandscapeField => (g,p)) from
          measurable_id.prodMk measurable_const)).comp_aemeasurable hl.aemeasurable
      apply ha.congr
      filter_upwards [hb] with ω hw
      exact (flow_eq_score_sup (flow_regular hw (landscape_slice_continuous _ _) (ht i) p).2 x).symm
    exact (hm _).sub (hm _)

end Shocks
end
