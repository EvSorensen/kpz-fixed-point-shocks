import Shocks.LevelPair
import Shocks.Transport

/-! The intensity of marked shock levels. The marked pair is pinned
at the rightmost crossing of the level. We keep the intensity unnormalized
so the transport identity applies before any integrability calculation. -/

open MeasureTheory Set Filter Topology StationaryHorizon
open scoped ENNReal

noncomputable section
namespace Shocks

variable {θ : ℝ} {z : InitialPair} {ν : Measure InitialPair}

theorem properGap_of_ordered (hθ : 0 < θ) (hz : z ∈ orderedPairs θ) : ProperGap z := by
  obtain ⟨⟨p,q⟩,⟨⟨⟨hp,hq⟩,hm⟩,_⟩,rfl⟩ := hz
  let g := fun x => path q x - path p x
  have hg (l : Filter ℝ) (hl : l ∈ ({atTop,atBot} : Set (Filter ℝ))) :
      ∀ᶠ x in l, θ < g x / x := by
    simp only [g,sub_div]
    exact ((hq l hl).sub (hp l hl)).eventually (lt_mem_nhds (by linarith))
  refine ⟨hm,tendsto_atBot.2 fun b => ?_,tendsto_atTop.2 fun b => ?_⟩
  · filter_upwards [hg atBot (by simp),eventually_lt_atBot 0,eventually_le_atBot (b/θ)]
      with x hx hneg hb
    change g x ≤ b
    exact le_trans ((lt_div_iff_of_neg hneg).mp hx).le
      ((mul_comm θ x).trans_le ((le_div_iff₀ hθ).mp hb))
  · filter_upwards [hg atTop (by simp),eventually_gt_atTop 0,eventually_ge_atTop (b/θ)]
      with x hx hpos hb
    change b ≤ g x
    exact ((div_le_iff₀ hθ).mp hb).trans
      ((mul_comm x θ).trans_le ((lt_div_iff₀ hpos).mp hx).le)

theorem Slopes.view {f : C(ℝ,ℝ)} {d : ℝ} (h : Slopes f d) (c : ℝ) :
    Slopes (viewAt c f) d := by
  intro l hl
  have ht : Tendsto (fun x => c+x) l l ∧ ∀ᶠ x in l, x ≠ 0 ∧ c+x ≠ 0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · have ha := tendsto_atTop_add_const_left atTop c (tendsto_id (α := ℝ))
      exact ⟨ha,((eventually_gt_atTop 0).and (ha.eventually (eventually_gt_atTop 0))).mono
        fun _ hx => ⟨hx.1.ne',hx.2.ne'⟩⟩
    · have ha := tendsto_atBot_add_const_left atBot c (tendsto_id (α := ℝ))
      exact ⟨ha,((eventually_lt_atBot 0).and (ha.eventually (eventually_lt_atBot 0))).mono
        fun _ hx => ⟨hx.1.ne,hx.2.ne⟩⟩
  have hz (y : ℝ) : Tendsto (fun x => y / x) l (𝓝 0) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · exact tendsto_const_nhds.div_atTop tendsto_id
    · exact tendsto_const_nhds.div_atBot tendsto_id
  have he := (((h l hl).comp ht.1).mul ((hz c).add_const 1)).sub (hz (f c))
  rw [zero_add,mul_one,sub_zero] at he
  apply he.congr'
  filter_upwards [ht.2] with x hx
  change f (c+x) / (c+x) * (c/x + 1) - f c / x = (f (c+x) - f c) / x
  field_simp [hx.1,hx.2]

theorem ordered_pairAt (hz : z ∈ orderedPairs θ) (c : ℝ) : pairAt c z ∈ orderedPairs θ := by
  obtain ⟨⟨p,q⟩,⟨⟨⟨hp,hq⟩,hm⟩,_⟩,rfl⟩ := hz
  have hl := Slopes.view (f := path p) hp c
  have hr := Slopes.view (f := path q) hq c
  refine ⟨(pack _ (hl.admissible (viewAt c (path p)).continuous),
    pack _ (hr.admissible (viewAt c (path q)).continuous)),⟨⟨⟨hl,hr⟩,?_⟩,?_⟩,rfl⟩
  · intro x y hxy
    change gapAt (pairAt c (path p,path q)) x ≤ gapAt (pairAt c (path p,path q)) y
    rw [gapAt_pairAt,gapAt_pairAt]
    exact sub_le_sub (hm (by linarith : c+x ≤ c+y)) le_rfl
  · change recenter c (path p) 0 = 0 ∧ recenter c (path q) 0 = 0
    simp [recenter]

def unitLevels : Set (InitialPair × ℝ) := {w | ⌊levelPoint w.1 w.2⌋ = 0}

theorem measurableSet_unitLevels : MeasurableSet unitLevels :=
  measurableSet_eq_fun measurable_levelPoint.floor measurable_const

def shockIntensity (ν : Measure InitialPair) : Measure InitialPair :=
  ((ν.prod volume).restrict unitLevels).map fun p => levelPair p.1 p.2

theorem shockIntensity_support (hθ : 0 < θ) (hz : ∀ᵐ z ∂ν, z ∈ orderedPairs θ) :
    ∀ᵐ z ∂shockIntensity ν, z ∈ orderedPairs θ ∧ z ∈ strictFrame := by
  have hs := (measurableSet_orderedPairs θ).inter measurableSet_strictFrame
  refine (ae_map_iff measurable_levelPair.aemeasurable hs).mpr (ae_restrict_of_ae ?_)
  refine (Measure.ae_prod_iff_ae_ae (measurable_levelPair hs)).mpr ?_
  filter_upwards [hz] with z h
  filter_upwards [(properGap_of_ordered hθ h).strict_ae] with a ha
  exact ⟨ordered_pairAt h _,ha⟩

theorem ProperGap.unit_iff (h : ProperGap z) (a : ℝ) :
    (z,a) ∈ unitLevels ↔ a ∈ Ico (gapAt z 0) (gapAt z 1) := by
  change ⌊levelPoint z a⌋ = 0 ↔ _
  rw [Int.floor_eq_iff]
  simp only [Int.cast_zero,zero_add,mem_Ico]
  rw [h.point_iff,lt_iff_not_ge,h.point_iff,not_le]

theorem shockIntensity_mass [SFinite ν] (hz : ∀ᵐ z ∂ν, ProperGap z) :
    shockIntensity ν univ = ∫⁻ z, ENNReal.ofReal (gapAt z 1 - gapAt z 0) ∂ν := by
  rw [shockIntensity,Measure.map_apply measurable_levelPair MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Measure.prod_apply measurableSet_unitLevels]
  apply lintegral_congr_ae
  filter_upwards [hz] with z h
  rw [show Prod.mk z ⁻¹' unitLevels = Ico (gapAt z 0) (gapAt z 1) from
    Set.ext fun a => h.unit_iff a,Real.volume_Ico]

end Shocks
end
