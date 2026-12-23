import Shocks.PitmanKernel
import StationaryHorizon.RecordPath

/-! Pathwise Pitman transform and recovery by future minima. -/

open MeasureTheory ProbabilityTheory StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

def pitmanPath (w : WienerPath) : WienerPath :=
  ⟨fun x => 2 * recordValue w x - w x, by
    exact (continuous_const.mul (recordValue_continuous.comp
      (continuous_const.prodMk continuous_id))).sub w.continuous⟩

theorem continuous_pitmanPath : Continuous pitmanPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_const.mul recordValue_continuous).sub continuous_eval

def afterTime (s : ℝ≥0) (w : WienerPath) : WienerPath :=
  ⟨fun t => w (s+t) - w s,by fun_prop⟩

theorem record_append (w : WienerPath) (s t : ℝ≥0) :
    recordValue w (s+t) = max (recordValue w s) (w s + recordValue (afterTime s w) t) := by
  apply le_antisymm
  · apply (recordValue_le _ _ _).mpr
    intro u hu
    rcases le_total u s with h|h
    · exact (le_recordValue w h).trans (le_max_left _ _)
    apply le_max_of_le_right
    have hle : u-s ≤ t := tsub_le_iff_right.mpr (hu.trans_eq (add_comm s t))
    have he := le_recordValue (afterTime s w) hle
    change w (s+(u-s)) - w s ≤ _ at he
    rw [add_tsub_cancel_of_le h] at he
    linarith
  · refine max_le ((recordValue_le _ _ _).mpr fun u hu =>
      le_recordValue w (hu.trans (le_self_add))) ?_
    rw [add_comm,← le_sub_iff_add_le]
    apply (recordValue_le _ _ _).mpr
    intro u hu
    exact sub_le_sub (le_recordValue w (show s+u ≤ s+t by gcongr)) le_rfl

theorem pitman_append (w : WienerPath) (s t : ℝ≥0) :
    pitmanPath w (s+t) = nextPitman (pitmanPath w s) (w s) (afterTime s w t)
      (recordValue (afterTime s w) t) := by
  simp only [pitmanPath,ContinuousMap.coe_mk,record_append,nextPitman,sub_add_cancel,
    show 2 * recordValue w s / 2 = recordValue w s by ring]
  change _ = 2 * _ - (w s + (w (s+t) - w s))
  ring

theorem pitman_future_min {w : WienerPath} (hw : Tendsto w atTop atTop) (t : ℝ≥0) :
    IsLeast (pitmanPath w '' Ici t) (recordValue w t) := by
  let a := recordValue w t
  have ht : w t ≤ a := le_recordValue w le_rfl
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop t).and (hw.eventually (eventually_ge_atTop a))).exists
  have hc : IsCompact (Icc t b ∩ w ⁻¹' {a}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage w.continuous)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hb w.continuous.continuousOn
    (show a ∈ Icc (w t) (w b) from ⟨ht,hb'⟩)
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨u,hu,he⟩ continuous_id.continuousOn
  have hh (y : ℝ≥0) (hy : t ≤ y) : a ≤ recordValue w y :=
    (recordValue_le _ _ _).mpr fun z hz => le_recordValue w (hz.trans hy)
  have hxe : w x = a := hx.2
  have hx' : recordValue w x = a := by
    refine le_antisymm ((recordValue_le _ _ _).mpr ?_) (hh x hx.1.1)
    intro y hy
    rcases le_total y t with h|h
    · exact le_recordValue w h
    by_contra! hya
    obtain ⟨z,hz,hze⟩ := intermediate_value_Icc h w.continuous.continuousOn
      (show a ∈ Icc (w t) (w y) from ⟨ht,hya.le⟩)
    have hle : x ≤ z := hmin ⟨⟨hz.1,hz.2.trans (hy.trans hx.1.2)⟩,hze⟩
    have hxy := le_antisymm hy (hle.trans hz.2)
    rw [hxy,hxe] at hya
    exact lt_irrefl _ hya
  constructor
  · refine ⟨x,hx.1.1,?_⟩
    change 2 * recordValue w x - w x = a
    rw [hx',hxe]; ring
  · rintro _ ⟨y,hy,rfl⟩
    change a ≤ 2 * recordValue w y - w y
    linarith [hh y hy,le_recordValue w (le_refl y)]

theorem pitman_inverse {w : WienerPath} (hw : Tendsto w atTop atTop) (t : ℝ≥0) :
    2 * sInf (pitmanPath w '' Ici t) - pitmanPath w t = w t := by
  rw [(pitman_future_min hw t).csInf_eq]
  simp only [pitmanPath,ContinuousMap.coe_mk]
  ring

def risingPaths := {w : WienerPath | Tendsto w atTop atTop}

theorem measurableSet_risingPaths : MeasurableSet risingPaths := by
  have he : risingPaths = ⋂ m : ℕ, ⋃ n : ℕ, ⋂ t : ℝ≥0, ⋂ (_ : (n:ℝ≥0) ≤ t),
      {w : WienerPath | (m:ℝ) ≤ w t} := by
    ext w
    simp only [risingPaths,mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · intro hw m
      obtain ⟨a,ha⟩ := eventually_atTop.mp (hw.eventually (eventually_ge_atTop (m:ℝ)))
      obtain ⟨n,hn⟩ := exists_nat_gt a
      exact ⟨n,fun t ht => ha t (hn.le.trans ht)⟩
    · intro hw
      apply tendsto_atTop.mpr
      intro a
      obtain ⟨m,hm⟩ := exists_nat_gt a
      obtain ⟨n,hn⟩ := hw m
      exact eventually_atTop.mpr ⟨n,fun t ht => hm.le.trans (hn t ht)⟩
  rw [he]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_eval_const _)).measurableSet

theorem pitman_embedding : MeasurableEmbedding (fun w : risingPaths => pitmanPath w.val) := by
  have := measurableSet_risingPaths.standardBorel
  apply (continuous_pitmanPath.measurable.comp measurable_subtype_coe).measurableEmbedding
  intro w u he
  change pitmanPath w.val = pitmanPath u.val at he
  apply Subtype.ext
  ext t
  rw [← pitman_inverse w.property t,he,pitman_inverse u.property t]

instance : Nonempty risingPaths :=
  ⟨⟨⟨fun x => (x:ℝ),by fun_prop⟩,NNReal.tendsto_coe_atTop.mpr tendsto_id⟩⟩

/-- A total measurable version of the inverse. Its value outside the
image is irrelevant for the inversion statement. -/
def inversePitman (w : WienerPath) : WienerPath := (pitman_embedding.invFun w).val

theorem measurable_inversePitman : Measurable inversePitman :=
  measurable_subtype_coe.comp pitman_embedding.measurable_invFun

theorem inverse_pitmanPath {w : WienerPath} (hw : Tendsto w atTop atTop) :
    inversePitman (pitmanPath w) = w :=
  congrArg Subtype.val (pitman_embedding.leftInverse_invFun (⟨w,hw⟩ : risingPaths))

theorem inverse_pitman_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {W : Ω → WienerPath} {Y : Ξ → WienerPath}
    (hm : AEMeasurable W P) (hw : ∀ᵐ ω ∂P, Tendsto (W ω) atTop atTop)
    (he : IdentDistrib Y (pitmanPath ∘ W) Q P) :
    IdentDistrib (inversePitman ∘ Y) W Q P := by
  refine (he.comp measurable_inversePitman).trans (IdentDistrib.of_ae_eq hm ?_).symm
  filter_upwards [hw] with ω h
  exact (inverse_pitmanPath h).symm

/-- Once the forward path law in Proposition D.1(i) is known, the
inverse law in part (ii) follows on a single event for all times. -/
theorem pitman_future_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {W : Ω → WienerPath} {Y : Ξ → WienerPath}
    (hm : AEMeasurable W P) (hw : ∀ᵐ ω ∂P, Tendsto (W ω) atTop atTop)
    (he : IdentDistrib Y (pitmanPath ∘ W) Q P) :
    ∃ B : Ξ → WienerPath, IdentDistrib B W Q P ∧
      ∀ᵐ ω ∂Q, ∀ t, B ω t = 2 * sInf (Y ω '' Ici t) - Y ω t := by
  refine ⟨_,inverse_pitman_law hm hw he,?_⟩
  let A := range (fun w : risingPaths => pitmanPath w.val)
  have ha : MeasurableSet A := pitman_embedding.measurableSet_range
  have hy : ∀ᵐ ω ∂Q, Y ω ∈ A := by
    have hu : ∀ᵐ y ∂Q.map Y, y ∈ A := by
      rw [he.map_eq]
      refine (ae_map_iff he.aemeasurable_snd ha).mpr ?_
      exact hw.mono fun ω h => ⟨⟨W ω,h⟩,rfl⟩
    exact ae_of_ae_map he.aemeasurable_fst hu
  filter_upwards [hy] with ω hω t
  obtain ⟨w,heq⟩ := hω
  change pitmanPath w.val = Y ω at heq
  rw [Function.comp_apply,← heq,inverse_pitmanPath w.property,pitman_inverse w.property]

end Shocks
end
