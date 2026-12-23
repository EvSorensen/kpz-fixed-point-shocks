import Shocks.UpdateCovariance
import Shocks.PalmEvolution
import StationaryHorizon.MoveLaw

/-! Independence of the forward slab at a random initial crossing.
Sampling a level in a fixed spatial interval biases the initial pair.
The spatially shifted slab still has its original law. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Set Filter Topology
noncomputable section
namespace Shocks

variable {P : ProbabilityMeasure LandscapeField} {t : ℝ} {ν : Measure InitialPair}

def slabLawAt (P : ProbabilityMeasure LandscapeField) {t : ℝ} (ht : 0 < t) :=
  P.toMeasure.map (continuumLandscapeSlab 0 t ht)

theorem slab_move (g : LandscapeField) (ht : 0 < t) (c : ℝ) :
    continuumLandscapeSlab 0 t ht (moveField c 0 0 g) =
      slabView c (continuumLandscapeSlab 0 t ht g) := by
  ext p
  have he := move_value c 0 0 g ht p.1 p.2
  simp only [zero_mul,add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
    landscapeValue_eq _ ht] at he
  simpa [slabView,moveField,add_comm] using he

theorem shifted_slab_law (hp : IsDirectedLandscapeLaw P) (ht : 0 < t) (c : ℝ) :
    MeasurePreserving (fun g => slabView c (continuumLandscapeSlab 0 t ht g))
      P.toMeasure (slabLawAt P ht) := by
  have hs : MeasurePreserving (continuumLandscapeSlab 0 t ht) P.toMeasure (slabLawAt P ht) :=
    ⟨measurable_slab ht,rfl⟩
  have hv : MeasurePreserving (moveField c 0 0) P.toMeasure P.toMeasure := by
    obtain ⟨σ,hσ,h⟩ := hp
    exact ⟨(moveField _ _ _).measurable,congrArg ProbabilityMeasure.toMeasure
      (move_law hσ h c 0 0)⟩
  simp_rw [← slab_move]
  exact hs.comp hv

abbrev MarkedInput := (LandscapeField × InitialPair) × ℝ

def markedInputLaw (P : ProbabilityMeasure LandscapeField) (ν : Measure InitialPair) :=
  ((P.toMeasure.prod ν).prod volume).restrict (levelsInUnit Prod.snd)

def readMarkedInput {t : ℝ} (ht : 0 < t) (w : MarkedInput) : PairInput :=
  (slabView (levelPoint w.1.2 w.2) (continuumLandscapeSlab 0 t ht w.1.1),
    levelPair w.1.2 w.2)

theorem markedInput_preserving [SFinite ν] (hp : IsDirectedLandscapeLaw P) (ht : 0 < t) :
    MeasurePreserving (readMarkedInput ht) (markedInputLaw P ν)
      ((slabLawAt P ht).prod (shockIntensity ν)) := by
  let μ := (ν.prod volume).restrict unitLevels
  let F := fun p : InitialPair × ℝ => levelPair p.1 p.2
  let J := fun (p : InitialPair × ℝ) (g : LandscapeField) =>
    slabView (levelPoint p.1 p.2) (continuumLandscapeSlab 0 t ht g)
  have hf : MeasurePreserving F μ (shockIntensity ν) := ⟨measurable_levelPair,rfl⟩
  have hm : Measurable (Function.uncurry J) :=
    continuous_slabView.measurable.comp ((measurable_levelPoint.comp measurable_fst).prodMk
      ((measurable_slab ht).comp measurable_snd))
  have hj := hf.skew_product (μc := P.toMeasure) (g := J) hm
    (μd := slabLawAt P ht) (.of_forall fun p => (shifted_slab_law hp ht _).map_eq)
  have hr : MeasurePreserving (fun w : MarkedInput => ((w.1.2,w.2),w.1.1))
      (markedInputLaw P ν) (μ.prod P.toMeasure) := by
    have hs := Measure.measurePreserving_swap.comp
      (measurePreserving_prodAssoc P.toMeasure ν (volume : Measure ℝ))
    refine ⟨hs.measurable,?_⟩
    change (markedInputLaw P ν).map _ = ((ν.prod volume).restrict unitLevels).prod P.toMeasure
    rw [Measure.restrict_prod_eq_prod_univ,← hs.map_eq,
      Measure.restrict_map hs.measurable (measurableSet_unitLevels.prod MeasurableSet.univ)]
    have he : levelsInUnit (@Prod.snd LandscapeField InitialPair) =
        (fun w : MarkedInput => ((w.1.2,w.2),w.1.1)) ⁻¹' (unitLevels ×ˢ univ) := by
      ext p
      simp [levelsInUnit,unitLevels]
    rw [markedInputLaw,he]
    rfl
  have : SFinite (shockIntensity ν) := by unfold shockIntensity; infer_instance
  have : SFinite (slabLawAt P ht) := by unfold slabLawAt; infer_instance
  exact Measure.measurePreserving_swap.comp (hj.comp hr)

end Shocks
end
