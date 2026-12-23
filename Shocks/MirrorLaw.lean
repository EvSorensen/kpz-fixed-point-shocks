import Shocks.MirrorPair

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

def mirrorLevel (p : InitialPair × ℝ) := (mirrorPair p.1,gapAt p.1 1-p.2)

theorem mirrorLevel_law {ν : Measure InitialPair} [IsProbabilityMeasure ν]
    (h : MeasurePreserving mirrorPair ν ν) :
    MeasurePreserving mirrorLevel (ν.prod volume) (ν.prod volume) := by
  have hm : Measurable (fun p : InitialPair × ℝ => gapAt p.1 1-p.2) := by
    unfold gapAt
    fun_prop
  apply h.skew_product (g := fun z a => gapAt z 1-a) hm
  refine ae_of_all _ fun z => ?_
  simpa only [Function.comp_def,sub_eq_add_neg] using
    ((measurePreserving_add_left (volume : Measure ℝ) (gapAt z 1)).comp
      (Measure.measurePreserving_neg volume)).map_eq

theorem crossingLaw_reverse {ν : Measure InitialPair} [IsProbabilityMeasure ν]
    (hm : MeasurePreserving mirrorPair ν ν) (hp : ∀ᵐ z ∂ν, ProperGap z) (θ : ℝ) :
    MeasurePreserving reversePair (crossingLaw θ ν) (crossingLaw θ ν) := by
  have h := mirrorLevel_law hm
  refine ⟨measurable_reversePair,?_⟩
  ext A ha
  have hr := measurable_reversePair ha
  have hl := measurable_levelPair ha
  rw [Measure.map_apply measurable_reversePair ha,crossingLaw,Measure.smul_apply,Measure.smul_apply,
    shockIntensity,Measure.map_apply measurable_levelPair hr,Measure.map_apply measurable_levelPair ha,
    Measure.restrict_apply (measurable_levelPair hr),Measure.restrict_apply hl,
    ← h.measure_preimage (hl.inter measurableSet_unitLevels).nullMeasurableSet]
  congr 1
  rw [Measure.prod_apply ((measurable_levelPair hr).inter measurableSet_unitLevels),
    Measure.prod_apply (h.measurable (hl.inter measurableSet_unitLevels))]
  apply lintegral_congr_ae
  filter_upwards [hp] with z hz
  apply measure_congr
  filter_upwards [hz.mirror_mark] with a he
  apply propext
  change (reversePair (levelPair z a) ∈ A ∧ (z,a) ∈ unitLevels) ↔
      (levelPair (mirrorPair z) (gapAt z 1-a) ∈ A ∧ (mirrorPair z,gapAt z 1-a) ∈ unitLevels)
  rw [he.1,he.2]

end Shocks
end
