import Shocks.PitmanPath

/-! Folding the driver at a record level. This operation changes its
terminal record while leaving its entire Pitman path fixed. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

def foldRecord (k : ℝ) (w : WienerPath) : WienerPath :=
  ⟨fun t => w t - 2 * max (recordValue w t - k) 0,by
    have hc : Continuous (recordValue w) :=
      recordValue_continuous.comp (continuous_const.prodMk continuous_id)
    exact w.continuous.sub (continuous_const.mul ((hc.sub continuous_const).max continuous_const))⟩

theorem continuous_foldRecord : Continuous (Function.uncurry foldRecord) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.snd.eval continuous_snd).sub (continuous_const.mul
    (((recordValue_continuous.comp (continuous_fst.snd.prodMk continuous_snd)).sub
      continuous_fst.fst).max continuous_const))

theorem recordValue_mono (w : WienerPath) : Monotone (recordValue w) := by
  intro u v huv
  exact (recordValue_le _ _ _).mpr fun s hs => le_recordValue w (hs.trans huv)

theorem recordValue_attained (w : WienerPath) (t : ℝ≥0) :
    ∃ u ≤ t, w u = recordValue w t := by
  have hc : IsCompact (Iic t) := by rw [← Icc_bot]; exact isCompact_Icc
  obtain ⟨u,hu,hm⟩ := hc.exists_isMaxOn nonempty_Iic w.continuous.continuousOn
  exact ⟨u,hu,le_antisymm (le_recordValue w hu)
    ((recordValue_le _ _ _).mpr fun s hs => hm hs)⟩

theorem record_contact_time {w : WienerPath} {k : ℝ} {t : ℝ≥0} (hk : w 0 ≤ k)
    (ht : k ≤ recordValue w t) :
    ∃ u ≤ t, w u = k ∧ recordValue w u = k := by
  obtain ⟨v,hv,he⟩ := recordValue_attained w t
  have hr : ∃ u ∈ Icc 0 v, w u = k :=
    intermediate_value_Icc zero_le w.continuous.continuousOn ⟨hk,ht.trans_eq he.symm⟩
  obtain ⟨r,hr',her⟩ := hr
  have hc : IsCompact (Icc 0 v ∩ w ⁻¹' {k}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage w.continuous)
  obtain ⟨u,hu,hm⟩ := hc.exists_isMinOn ⟨r,hr',her⟩ continuous_id.continuousOn
  have he' : w u = k := hu.2
  refine ⟨u,hu.1.2.trans hv,he',le_antisymm ?_ (he'.symm.trans_le (le_recordValue w le_rfl))⟩
  apply (recordValue_le _ _ _).mpr
  intro s hs
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc (show 0 ≤ s from zero_le)
    w.continuous.continuousOn (show k ∈ Icc (w 0) (w s) from ⟨hk,h.le⟩)
  have huq : u ≤ q := hm ⟨⟨hq.1,hq.2.trans (hs.trans hu.1.2)⟩,hq'⟩
  exact h.ne (hq'.symm.trans (congrArg w (le_antisymm hq.2 (hs.trans huq))))

theorem record_fold {w : WienerPath} {k : ℝ} (hk : w 0 ≤ k) (t : ℝ≥0) :
    recordValue (foldRecord k w) t = min k (recordValue w t) := by
  apply le_antisymm
  · apply (recordValue_le _ _ _).mpr
    intro u hu
    change w u - 2 * max (recordValue w u - k) 0 ≤ _
    have hh := le_recordValue w (le_refl u)
    have hm := recordValue_mono w hu
    exact le_min (by linarith [le_max_left (recordValue w u-k) 0,le_max_right (recordValue w u-k) 0])
      (by linarith [le_max_right (recordValue w u-k) 0])
  · rcases le_total k (recordValue w t) with h|h
    · obtain ⟨u,hu,he,hr⟩ := record_contact_time hk h
      simpa [foldRecord,he,hr,min_eq_left h] using le_recordValue (foldRecord k w) hu
    obtain ⟨u,hu,he⟩ := recordValue_attained w t
    have hr := (recordValue_mono w hu).trans h
    simpa [foldRecord,he,max_eq_right (sub_nonpos.mpr hr),min_eq_right h]
      using le_recordValue (foldRecord k w) hu

theorem pitman_fold {w : WienerPath} {k : ℝ} (hk : w 0 ≤ k) :
    pitmanPath (foldRecord k w) = pitmanPath w := by
  ext t
  change 2 * recordValue (foldRecord k w) t - (w t - 2 * max (recordValue w t - k) 0) =
    2 * recordValue w t - w t
  rw [record_fold hk]
  rcases le_total k (recordValue w t) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]
    ring

end Shocks
end
