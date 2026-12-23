import Shocks.RecordRecovery

/-! First attainment of the maximum on a finite interval. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T t : ℝ≥0} {w : WienerPath} {k : ℝ}

def firstMax (T : ℝ≥0) (w : WienerPath) : ℝ≥0 :=
  sInf (Iic T ∩ w ⁻¹' {recordValue w T})

theorem firstMax_spec (T : ℝ≥0) (w : WienerPath) :
    firstMax T w ≤ T ∧ w (firstMax T w) = recordValue w T := by
  have hc : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  obtain ⟨u,hu,he⟩ := recordValue_attained w T
  exact (hc.inter_right (isClosed_singleton.preimage w.continuous)).sInf_mem ⟨u,hu,he⟩

theorem firstMax_le_iff (w : WienerPath) (T t : ℝ≥0) :
    firstMax T w ≤ t ↔ recordValue w T ≤ recordValue w (min t T) := by
  obtain ⟨hu,he⟩ := firstMax_spec T w
  constructor
  · intro h
    exact he.symm.trans_le (le_recordValue w (le_min h hu))
  intro h
  obtain ⟨u,hu,he⟩ := recordValue_attained w (min t T)
  have hr := le_antisymm (recordValue_mono w (min_le_right t T)) h
  exact (csInf_le (OrderBot.bddBelow _) (show u ∈ Iic T ∩ w ⁻¹' {recordValue w T} from
    ⟨hu.trans (min_le_right _ _),he.trans hr⟩)).trans (hu.trans (min_le_left _ _))

theorem measurable_firstMax (T : ℝ≥0) : Measurable (firstMax T) := by
  apply measurable_of_Iic
  intro t
  have hm (u : ℝ≥0) : Measurable (fun w => recordValue w u) :=
    recordValue_continuous.measurable.comp (measurable_id.prodMk measurable_const)
  simp only [preimage_ofPred_eq,Iic,firstMax_le_iff]
  exact measurableSet_le (hm _) (hm _)

theorem record_stopAt (w : WienerPath) (ht : t ≤ T) :
    recordValue (stopAt T w) t = recordValue w t :=
  congrArg sSup ((stopAt_before w T).mono (Iic_subset_Iic.mpr ht)).image_eq

theorem firstMax_stopAt (T : ℝ≥0) (w : WienerPath) : firstMax T (stopAt T w) = firstMax T w := by
  apply le_antisymm
  · rw [firstMax_le_iff,record_stopAt _ le_rfl,record_stopAt _ (min_le_right _ _)]
    exact (firstMax_le_iff w T _).mp le_rfl
  have h := (firstMax_le_iff (stopAt T w) T _).mp le_rfl
  rw [record_stopAt _ le_rfl,record_stopAt _ (min_le_right _ _)] at h
  exact (firstMax_le_iff w T _).mpr h

theorem firstMax_fold_le (hk : w 0 ≤ k) (hk' : k ≤ recordValue w T) (ht : t ≤ T) :
    firstMax T (foldRecord k w) ≤ t ↔ k ≤ recordValue w t := by
  rw [firstMax_le_iff,min_eq_left ht,record_fold hk,record_fold hk,min_eq_left hk',le_min_iff,
    and_iff_right le_rfl]

end Shocks
end
