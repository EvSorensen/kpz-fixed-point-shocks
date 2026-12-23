import Shocks.RightModel
import Shocks.BrownianInputs
import Shocks.RadialObservation

/-! Splitting four independent two-sided Brownian motions into
independent halves and reflecting the drift coordinate on the left. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology Real
open scoped NNReal
noncomputable section
namespace Shocks

abbrev HalfInput := WienerPath × WienerTriple
abbrev halfInputLaw := wiener.prod tripleWiener

def splitFour (p : Fin 4 → WienerPair) : HalfInput × HalfInput :=
  (( (p 0).1,(p 1).1,(p 2).1,(p 3).1),
    ( (p 0).2,(p 1).2,(p 2).2,(p 3).2))

theorem splitFour_law :
    MeasurePreserving splitFour (Measure.pi (fun _ : Fin 4 => doubleWiener))
      (halfInputLaw.prod halfInputLaw) := by
  have h₂ := (regroup_pairs wiener wiener wiener wiener).comp
    (measurePreserving_piFinTwo (fun _ : Fin 2 => doubleWiener))
  have h₃ := (regroup_pairs wiener wiener doubleWiener doubleWiener).comp
    (((MeasurePreserving.id doubleWiener).prod h₂).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => doubleWiener) 0))
  exact (regroup_pairs wiener wiener tripleWiener tripleWiener).comp
    (((MeasurePreserving.id doubleWiener).prod h₃).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => doubleWiener) 0))

def flipAxis (p : HalfInput) : HalfInput := (p.1,-p.2.1,p.2.2)

theorem flipAxis_law : MeasurePreserving flipAxis halfInputLaw halfInputLaw := by
  have h := wiener_rotation (a := 1) (b := 0) (c := 0) (d := -1)
    (by norm_num) (by norm_num) (by norm_num)
  have hn : MeasurePreserving (fun w : WienerPath => -w) wiener wiener := by
    refine ⟨by fun_prop,?_⟩
    have he : (fun w : WienerPath => -w) ∘ (Prod.snd : WienerPair → WienerPath) =
        wienerLine 0 (-1) := by funext p; simp [wienerLine]
    have hs : MeasurePreserving (Prod.snd : WienerPair → WienerPath) doubleWiener wiener :=
      measurePreserving_snd
    calc
      _ = doubleWiener.map (fun w => -w.2) :=
        (congrArg (Measure.map (fun w => -w)) hs.map_eq.symm).trans
          (Measure.map_map (by fun_prop) hs.measurable)
      _ = wiener := by
        rw [show (fun w : WienerPair => -w.2) = wienerLine 0 (-1) from he]
        exact (hs.comp h).map_eq
  exact (MeasurePreserving.id wiener).prod (hn.prod (MeasurePreserving.id doubleWiener))

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {B : Ω → FourPaths}

theorem BrownianInputs.sides (hb : BrownianInputs Q B) :
    HasLaw (fun ω i => pathSides (B ω i)) (Measure.pi (fun _ => doubleWiener)) Q := by
  have hi := hb.indep.comp (fun _ => pathSides) (fun _ => continuous_pathSides.measurable)
  apply hi.hasLaw_pi
  intro i
  have hm := (hb.paths i).aemeasurable_and_zero_provider.1
  have hh := pathSides_law hm.measurable_mk ((hb.paths i).congr_paths hm.ae_eq_mk)
  exact ⟨continuous_pathSides.measurable.comp_aemeasurable hm,
    (Measure.map_congr (hm.ae_eq_mk.mono fun ω h => congrArg pathSides h)).trans hh.map_eq⟩

theorem pathSides_embedding : MeasurableEmbedding pathSides := by
  apply continuous_pathSides.measurable.measurableEmbedding
  intro p q h
  ext x
  rcases le_total 0 x with hx|hx
  · exact DFunLike.congr_fun (congrArg Prod.snd h) (⟨x,hx⟩ : ℝ≥0)
  have he := DFunLike.congr_fun (congrArg Prod.fst h) (⟨-x,neg_nonneg.mpr hx⟩ : ℝ≥0)
  change p (- -x) = q (- -x) at he
  simpa using he

theorem radial_sides_eq (θ : ℝ) (B : FourPaths) :
    pathSides (radialPath θ B) =
      Prod.map (halfShock θ ∘ flipAxis) (halfShock θ) (splitFour (fun i => pathSides (B i))) := by
  apply Prod.ext
  · ext t
    change B 0 (-t) + radial (B 1 (-t) + 2*θ*(-t)) (B 2 (-t)) (B 3 (-t)) =
      B 0 (-t) + radial (-B 1 (-t) + 2*θ*t) (B 2 (-t)) (B 3 (-t))
    rw [show B 1 (-t) + 2*θ*(-t) = -(-B 1 (-t) + 2*θ*t) by ring]
    simp only [radial,neg_sq]
  · rfl

theorem BrownianInputs.radial_sides (hb : BrownianInputs Q B) (θ : ℝ) :
    HasLaw (pathSides ∘ radialPath θ ∘ B) ((halfShockLaw θ).prod (halfShockLaw θ)) Q := by
  have hm : MeasurePreserving (halfShock θ) halfInputLaw (halfShockLaw θ) :=
    ⟨measurable_halfShock θ,rfl⟩
  have hs := ((hm.comp flipAxis_law).prod hm).hasLaw.comp
    (splitFour_law.hasLaw.comp hb.sides)
  rw [show pathSides ∘ radialPath θ ∘ B = _ from funext fun ω => radial_sides_eq θ (B ω)]
  exact hs

end Shocks
end
