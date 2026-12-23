import StationaryHorizon.RecordPath
import StationaryHorizon.Reflection

/-! Joint distribution of a standard Brownian motion and its running
maximum. The reflected measure is kept on the left to avoid subtraction
of extended nonnegative reals. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

theorem record_reached_iff {w : WienerPath} (hw : w 0 = 0)
    (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    a ≤ recordValue w T ↔ ∃ t ≤ T, w t = a := by
  constructor
  · intro h
    have hc : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    obtain ⟨x,hx,hh⟩ := hc.exists_isMaxOn nonempty_Iic w.continuous.continuousOn
    have h₁ : a ≤ w x := h.trans ((recordValue_le _ _ _).mpr fun t ht => hh ht)
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show 0 ≤ x from zero_le)
      w.continuous.continuousOn (show a ∈ Icc (w 0) (w x) from ⟨hw.trans_le ha,h₁⟩)
    exact ⟨t,ht.2.trans hx,he⟩
  · rintro ⟨t,ht,rfl⟩
    exact le_recordValue _ ht

theorem crossed_record_iff {w : WienerPath} (hw : w 0 = 0)
    (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    w ∈ brownianChamberPath T 0 ⁻¹' crossedBelow T a ↔
      a ≤ recordValue w T ∧ w T < a := by
  rw [record_reached_iff hw T ha]
  constructor
  · rintro ⟨⟨u,hu⟩,hv⟩
    change 0 + w ⟨u.1,u.2.1⟩ = a at hu
    change 0 + w T < a at hv
    exact ⟨⟨⟨u.1,u.2.1⟩,u.2.2,by simpa only [zero_add] using hu⟩,by simpa using hv⟩
  · rintro ⟨⟨t,ht,he⟩,hv⟩
    refine ⟨⟨⟨t,t.2,ht⟩,?_⟩,?_⟩
    · change 0 + w t = a
      rwa [zero_add]
    · change 0 + w T < a
      rwa [zero_add]

theorem wiener_record_joint (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a)
    {s : Set ℝ} (hs : MeasurableSet s) :
    wiener {w : WienerPath | w T ∈ s ∧ recordValue w T < a} +
      gaussianReal (2*a) T (s ∩ Iio a) = gaussianReal 0 T (s ∩ Iio a) := by
  let A := {w : WienerPath | w T ∈ s ∧ w T < a}
  let B := brownianChamberPath T 0 ⁻¹' crossedBelow T a
  let X := fun w : WienerPath => w T
  let Y := fun w : WienerPath => 2*a - w T
  have hm : Measurable X := ContinuousMap.measurable_eval _
  have hn : Measurable Y := measurable_const.sub hm
  have hb : MeasurableSet B := (measurable_chamberPath T) (measurable_crossedBelow T a)
  have hx : HasLaw X (gaussianReal 0 T) wiener :=
    DL.standardWienerPathLaw_isBrownian.hasLaw_eval T
  have hy : wiener.map Y = gaussianReal (2*a) T := by
    change wiener.map ((fun x => 2*a - x) ∘ X) = _
    rw [← Measure.map_map (show Measurable (fun x : ℝ => 2*a-x) from measurable_const.sub measurable_id) hm,hx.map_eq,
      gaussianReal_map_const_sub,sub_zero]
  have hw : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  have h₁ : wiener {w : WienerPath | w T ∈ s ∧ recordValue w T < a} = wiener (A \ B) := by
    apply measure_congr
    filter_upwards [hw] with w h
    apply propext
    simp only [A,B,Set.mem_sdiff,mem_ofPred_eq,crossed_record_iff h T ha]
    constructor
    · rintro ⟨hu,hv⟩
      exact ⟨⟨hu,(le_recordValue w le_rfl).trans_lt hv⟩,fun hh => hv.not_ge hh.1⟩
    · rintro ⟨⟨hu,hv⟩,hh⟩
      exact ⟨hu,lt_of_not_ge fun he => hh ⟨he,hv⟩⟩
  have h₂ : gaussianReal (2*a) T (s ∩ Iio a) = wiener (A ∩ B) := by
    have he : (wiener.restrict B).map X = (wiener.restrict {w | a < w T}).map Y :=
      crossedBelow_endpoint T ha
    have hv := congrArg (fun μ : Measure ℝ => μ s) he
    rw [Measure.map_apply hm hs,Measure.map_apply hn hs,Measure.restrict_apply (hm hs),
      Measure.restrict_apply (hn hs)] at hv
    have hz : Y ⁻¹' (s ∩ Iio a) = Y ⁻¹' s ∩ {w | a < w T} := by
      ext w
      simp only [preimage_inter,mem_inter_iff,mem_preimage,mem_Iio,mem_ofPred_eq,Y]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
    rw [← hy,Measure.map_apply hn (hs.inter measurableSet_Iio),hz,← hv]
    apply measure_congr
    filter_upwards [hw] with w h
    apply propext
    simp only [mem_inter_iff,A,X,mem_preimage,mem_ofPred_eq]
    change w T ∈ s ∧ w ∈ B ↔ (w T ∈ s ∧ w T < a) ∧ w ∈ B
    have ht : w ∈ B → w T < a := fun hB => ((crossed_record_iff h T ha).mp hB).2
    tauto
  rw [h₁,h₂,measure_sdiff_add_inter A hb,← hx.map_eq,Measure.map_apply hm (hs.inter measurableSet_Iio)]
  rfl

end Shocks
end
