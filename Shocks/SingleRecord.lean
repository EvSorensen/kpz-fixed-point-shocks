import Shocks.RecordProduct
import Shocks.FirstMaximum

/-! A level sampled with Lebesgue measure almost surely misses every
flat interval of the record process. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def singleRecord (w : WienerPath) (k : ℝ) :=
  ∀ s t : ℝ≥0, recordValue w s = k → recordValue w t = k → s = t

theorem singleRecord_of_rat {w : WienerPath} {k : ℝ}
    (h : ∀ q : ℚ, recordValue w (q:ℝ).toNNReal ≠ k) : singleRecord w k := by
  have he (s t : ℝ≥0) (hs : recordValue w s = k) (ht : recordValue w t = k) : t ≤ s := by
    by_contra! hh
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (s:ℝ) < t from hh)
    have hu : s ≤ (q:ℝ).toNNReal := by
      simpa using Real.toNNReal_le_toNNReal hq.le
    have hv : (q:ℝ).toNNReal ≤ t := by
      simpa using Real.toNNReal_le_toNNReal hq'.le
    exact h q (le_antisymm ((recordValue_mono w hv).trans_eq ht)
      (hs.symm.trans_le (recordValue_mono w hu)))
  exact fun s t hs ht => le_antisymm (he t s ht hs) (he s t hs ht)

theorem marked_single (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂markedRecords a T, singleRecord (slopePath a p.1) p.2 := by
  have h (q : ℚ) : ∀ᵐ p ∂markedRecords a T, driftMax a (q:ℝ).toNNReal p.1 ≠ p.2 := by
    have hm : MeasurableSet {p : WienerPath × ℝ | driftMax a (q:ℝ).toNNReal p.1 = p.2} :=
      measurableSet_eq_fun ((measurable_driftMax _ _).comp measurable_fst) measurable_snd
    rw [ae_iff]
    simp only [ne_eq,not_not]
    rw [markedRecords_apply a T hm]
    have he (w : WienerPath) :
        Prod.mk w ⁻¹' {p : WienerPath × ℝ | driftMax a (q:ℝ).toNNReal p.1 = p.2} =
          {driftMax a (q:ℝ).toNNReal w} := Set.ext fun _ => eq_comm
    simp only [he,measure_inter_null_of_null_left _ (measure_singleton _),lintegral_zero,mul_zero]
  exact (ae_all_iff.mpr h).mono fun _ hp => singleRecord_of_rat hp

variable {w : WienerPath} {k : ℝ} {t T : ℝ≥0}

theorem singleRecord.contact (h : singleRecord w k) (he : recordValue w t = k) :
    w t = k := by
  obtain ⟨s,hs,hs'⟩ := recordValue_attained w t
  have hr := le_antisymm ((recordValue_mono w hs).trans_eq he)
    ((hs'.trans he).symm.trans_le (le_recordValue w (le_refl s)))
  exact (congrArg w (h t s he hr)).trans (hs'.trans he)

theorem singleRecord.fold_peak (h : singleRecord w k) (he : recordValue w t = k)
    (u : ℝ≥0) : foldRecord k w u = k ↔ u = t := by
  have hh := le_recordValue w (le_refl u)
  change w u - 2 * max (recordValue w u-k) 0 = k ↔ _
  constructor
  · intro hu
    apply h _ _ _ he
    linarith [le_max_left (recordValue w u-k) 0,le_max_right (recordValue w u-k) 0]
  rintro rfl
  simp [he,h.contact he]

theorem singleRecord.fold_firstMax (h : singleRecord w k) (he : recordValue w t = k)
    (ht : t ≤ T) : firstMax T (foldRecord k w) = t := by
  apply (h.fold_peak he _).mp
  have hw := (le_recordValue w (show 0 ≤ t from zero_le)).trans_eq he
  rw [(firstMax_spec T _).2,record_fold hw,min_eq_left (he.symm.trans_le (recordValue_mono w ht))]

theorem fold_before (he : recordValue w t = k) :
    backward t (foldRecord k w) = backward t w := by
  ext u
  have hu : recordValue w (t-u) ≤ k := (recordValue_mono w tsub_le_self).trans_eq he
  simp [backward,foldRecord,he,max_eq_right (sub_nonpos.mpr hu)]

theorem fold_after (he : recordValue w t = k) (hw : w t = k) :
    -afterTime t (foldRecord k w) = pitmanPath (afterTime t w) := by
  ext u
  have h₀ : 0 ≤ recordValue (afterTime t w) u := by
    have hz : afterTime t w 0 = 0 := by simp [afterTime]
    exact hz.symm.trans_le (le_recordValue _ (show 0 ≤ u from zero_le))
  have hu : recordValue w (t+u) = k + recordValue (afterTime t w) u := by
    rw [record_append,he,hw,max_eq_right (le_add_of_nonneg_right h₀)]
  change -((w (t+u)-2*max (recordValue w (t+u)-k) 0) -
    (w t-2*max (recordValue w t-k) 0)) =
      2*recordValue (afterTime t w) u - (w (t+u) - w t)
  rw [hu,add_sub_cancel_left,max_eq_left h₀,he,sub_self,max_self]
  ring

end Shocks
end
