import Shocks.SingleRecord

/-! The two wings of a folded path. The left wing is stopped at the
origin. For the right wing we also keep the fresh extension beyond T. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def markedPath (a : ℝ) (p : WienerPath × ℝ) := foldRecord p.2 (slopePath a p.1)

theorem measurable_markedPath (a : ℝ) : Measurable (markedPath a) :=
  continuous_foldRecord.measurable.comp
    (measurable_snd.prodMk ((measurable_slopePath a).comp measurable_fst))

def cutTime (a : ℝ) (T : ℝ≥0) (p : WienerPath × ℝ) := windowTime T (recordCut a T p)

theorem marked_contact (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂markedRecords a T, cutTime a T p ≤ T ∧
      recordValue (slopePath a p.1) (cutTime a T p) = p.2 := by
  have hh : ∀ᵐ p ∂markedRecords a T, recordCut a T p ∈ Ico 0 1 := by
    rw [ae_iff,markedRecords,levelWindow,Measure.smul_apply,smul_eq_mul]
    have hm := ae_restrict_mem (μ := wiener.prod (volume : Measure ℝ))
      (show MeasurableSet (recordCut a T ⁻¹' Ico 0 1) from measurable_recordCut a T measurableSet_Ico)
    exact mul_eq_zero_of_right _ (ae_iff.mp hm)
  filter_upwards [hh] with p hp
  have ht := windowTime_mono T hp.2.le
  have he := (proper_windowPair T (slopePath a p.1)).at_level p.2
  rw [gap_windowPair] at he
  change windowHeight T (slopePath a p.1) (recordCut a T p) = p.2 at he
  rw [windowHeight_inside ⟨hp.1,hp.2.le⟩] at he
  exact ⟨by simpa [cutTime,windowTime] using ht,he⟩

theorem marked_peak (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂markedRecords a T, firstMax T (markedPath a p) = cutTime a T p ∧
      ∀ u, markedPath a p u = p.2 ↔ u = cutTime a T p := by
  filter_upwards [marked_contact a T,marked_single a T] with p h hs
  exact ⟨hs.fold_firstMax h.2 h.1,hs.fold_peak h.2⟩

def leftWing (T : ℝ≥0) (w : WienerPath) := backward (firstMax T w) w
def rightWing (T : ℝ≥0) (w : WienerPath) := -afterTime (firstMax T w) w

theorem measurable_leftWing (T : ℝ≥0) : Measurable (leftWing T) :=
  continuous_backward.measurable.comp ((measurable_firstMax T).prodMk measurable_id)

theorem measurable_rightWing (T : ℝ≥0) : Measurable (rightWing T) :=
  (continuous_forward.measurable.comp ((measurable_firstMax T).prodMk measurable_id)).neg

theorem afterTime_slope (a : ℝ) (w : WienerPath) (s : ℝ≥0) :
    afterTime s (slopePath a w) = slopePath a (brownianIncrementPath s w) := by
  ext t
  change w (s+t) + a*((s+t:ℝ≥0):ℝ) - (w s + a*(s:ℝ)) = w (s+t) - w s + a*(t:ℝ)
  rw [NNReal.coe_add]
  ring

theorem marked_wings (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂markedRecords a T, leftWing T (markedPath a p) = sampledPast a T p ∧
      rightWing T (markedPath a p) = pitmanPath (slopePath a (sampledFuture a T p)) := by
  filter_upwards [marked_contact a T,marked_single a T,marked_peak a T] with p h hs hp
  rw [leftWing,rightWing,hp.1,markedPath,fold_before h.2,fold_after h.2 (hs.contact h.2),
    afterTime_slope]
  exact ⟨rfl,rfl⟩

theorem marked_wings_law (ha : 0 < a) (ht : 0 < T) :
    (markedRecords a T).map (fun p => (leftWing T (markedPath a p),rightWing T (markedPath a p))) =
      ((markedRecords a T).map (leftWing T ∘ markedPath a)).prod
        (tripleWiener.map (driftRadius a)) := by
  have hu : Measurable (sampledPast a T) :=
    (continuous_recordPast a T).measurable.comp ((measurable_recordCut a T).prodMk measurable_fst)
  have hv : Measurable (sampledFuture a T) :=
    (continuous_recordFuture T).measurable.comp ((measurable_recordCut a T).prodMk measurable_fst)
  have hm := continuous_pitmanPath.measurable.comp (measurable_slopePath a)
  have : IsProbabilityMeasure (markedRecords a T) := markedRecords_probability ha ht
  have : IsProbabilityMeasure ((markedRecords a T).map (sampledPast a T)) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have he := congrArg (Measure.map (Prod.map id (pitmanPath ∘ slopePath a))) (sampled_product ha ht)
  rw [Measure.map_map (measurable_id.prodMap hm) (hu.prodMk hv),
    ← Measure.map_prod_map _ _ measurable_id hm,Measure.map_id,(pitman_with_drift a).map_eq] at he
  have hl : (leftWing T ∘ markedPath a) =ᵐ[markedRecords a T] sampledPast a T :=
    (marked_wings a T).mono fun _ h => h.1
  rw [Measure.map_congr hl,← he]
  apply Measure.map_congr
  exact (marked_wings a T).mono fun p h => Prod.ext h.1 h.2

end Shocks
end
