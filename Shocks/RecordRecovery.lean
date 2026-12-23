import Shocks.FoldRecord
import Shocks.PitmanDrift

/-! On a finite interval the Pitman path and the terminal record
together determine the entire driver. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped NNReal
noncomputable section
namespace Shocks

variable {T t : ℝ≥0} {w v : WienerPath}

theorem record_le_of_pitman (he : EqOn (pitmanPath w) (pitmanPath v) (Iic T))
    (hr : recordValue w T ≤ recordValue v T) (ht : t ≤ T) :
    recordValue w t ≤ recordValue v t := by
  by_contra! h
  obtain ⟨a,ha,hb⟩ := exists_between h
  obtain ⟨u,hu,hu',hu''⟩ := record_contact_time
    ((le_recordValue v (show 0 ≤ t from zero_le)).trans ha.le)
    ((hb.le.trans (recordValue_mono w ht)).trans hr)
  have htu : t ≤ u := le_of_not_gt fun h' =>
    ha.not_ge (hu''.symm.trans_le (recordValue_mono v h'.le))
  have he' : 2 * recordValue w u - w u = 2 * recordValue v u - v u := he hu
  linarith [le_recordValue w (le_refl u),recordValue_mono w htu]

theorem pitman_terminal_injective (he : EqOn (pitmanPath w) (pitmanPath v) (Iic T))
    (hr : recordValue w T = recordValue v T) : EqOn w v (Iic T) := by
  intro t ht
  have he' : 2 * recordValue w t - w t = 2 * recordValue v t - v t := he ht
  linarith [record_le_of_pitman he hr.le ht,record_le_of_pitman he.symm hr.ge ht]

theorem stopAt_before (w : WienerPath) (T : ℝ≥0) : EqOn (stopAt T w) w (Iic T) := by
  intro t ht
  exact congrArg w (min_eq_left ht)

theorem stopAt_congr (h : EqOn w v (Iic T)) : stopAt T w = stopAt T v := by
  ext t
  exact h (show min t T ∈ Iic T from min_le_right t T)

def stoppedWiener (T : ℝ≥0) := {w : WienerPath | stopAt T w = w}

instance (T : ℝ≥0) : Nonempty (stoppedWiener T) := ⟨⟨0,rfl⟩⟩

theorem terminal_embedding (T : ℝ≥0) :
    MeasurableEmbedding (fun w : stoppedWiener T =>
      (stopAt T (pitmanPath w.val),recordValue w.val T)) := by
  have h : MeasurableSet (stoppedWiener T) :=
    measurableSet_eq_fun (stopAt_measurable T) measurable_id
  have := h.standardBorel
  have hr : Measurable (fun w => recordValue w T) :=
    recordValue_continuous.measurable.comp (measurable_id.prodMk measurable_const)
  apply ((((stopAt_measurable T).comp continuous_pitmanPath.measurable).prodMk hr).comp
    measurable_subtype_coe).measurableEmbedding
  intro w v he
  have h1 : stopAt T (pitmanPath w.val) = stopAt T (pitmanPath v.val) := congrArg Prod.fst he
  have h2 : recordValue w.val T = recordValue v.val T := congrArg Prod.snd he
  have hw : stopAt T w.val = w.val := w.property
  have hv : stopAt T v.val = v.val := v.property
  apply Subtype.ext
  refine hw.symm.trans ((stopAt_congr (pitman_terminal_injective ?_ h2)).trans hv)
  exact (stopAt_before _ _).symm.trans (h1 ▸ stopAt_before _ _)

def recoverAt (T : ℝ≥0) (p : WienerPath × ℝ) : WienerPath :=
  ((terminal_embedding T).invFun p).val

theorem measurable_recoverAt (T : ℝ≥0) : Measurable (recoverAt T) :=
  measurable_subtype_coe.comp (terminal_embedding T).measurable_invFun

theorem recoverAt_record (w : WienerPath) (T : ℝ≥0) :
    recoverAt T (stopAt T (pitmanPath w),recordValue w T) = stopAt T w := by
  have hh := stopAt_before w T
  have he : recordValue (stopAt T w) T = recordValue w T := congrArg sSup hh.image_eq
  rw [← stopAt_congr (pitman_congr _ _ hh),← he]
  exact congrArg Subtype.val ((terminal_embedding T).leftInverse_invFun
    (⟨stopAt T w,stopAt_congr hh⟩ : stoppedWiener T))

theorem recoverAt_fold (w : WienerPath) (T : ℝ≥0) {k : ℝ} (hk : w 0 ≤ k)
    (hk' : k ≤ recordValue w T) :
    recoverAt T (stopAt T (pitmanPath w),k) = stopAt T (foldRecord k w) := by
  simpa only [pitman_fold hk,record_fold hk,min_eq_left hk'] using
    recoverAt_record (foldRecord k w) T

end Shocks
end
