import Shocks.MarkedInput
import Shocks.PalmEvolution

/-! Invariance of the crossing intensity for a spatially stationary pair
which is invariant under separately pinning both evolved profiles. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Set Filter Topology
noncomputable section
namespace Shocks

variable {P : ProbabilityMeasure LandscapeField} {t θ : ℝ} {ν : Measure InitialPair}

def outputPair {t : ℝ} (ht : 0 < t) (p : LandscapeField × InitialPair) :=
  pinnedUpdate (continuumLandscapeSlab 0 t ht p.1) p.2

theorem measurable_outputPair (ht : 0 < t) : Measurable (outputPair ht) :=
  by
    have he : outputPair ht = Function.uncurry pinnedUpdate ∘
        (fun p : LandscapeField × InitialPair => (continuumLandscapeSlab 0 t ht p.1,p.2)) := by
      funext p
      simp only [Function.uncurry,Function.comp_apply,outputPair]
    rw [he]
    exact measurable_pinnedUpdate.comp (((measurable_slab ht).comp measurable_fst).prodMk measurable_snd)

theorem shockIntensity_invariant [IsProbabilityMeasure ν] (hp : IsDirectedLandscapeLaw P)
    (ht : 0 < t) (hθ : 0 < θ) (hz : ∀ᵐ z ∂ν, z ∈ orderedPairs θ)
    (hs : ∀ c : ℝ, MeasurePreserving (pairAt c) ν ν)
    (he : MeasurePreserving (outputPair ht) (P.toMeasure.prod ν) ν) :
    ((slabLawAt P ht).prod (shockIntensity ν)).map (Function.uncurry evolveFrame) =
      shockIntensity ν := by
  let μ := P.toMeasure.prod ν
  let d := fun p : LandscapeField × InitialPair =>
    gapOffset (continuumLandscapeSlab 0 t ht p.1) p.2
  have hd : Measurable d :=
    by
      have heq : d = Function.uncurry gapOffset ∘
          (fun p : LandscapeField × InitialPair => (continuumLandscapeSlab 0 t ht p.1,p.2)) := by
        funext p
        simp only [Function.uncurry,Function.comp_apply,d]
      rw [heq]
      exact measurable_gapOffset.comp (((measurable_slab ht).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  have hh : ∀ᵐ p ∂μ, GlobalParabolicBound (landscapeValue p.1) (C p.1) ∧
      p.2 ∈ orderedPairs θ ∧ outputPair ht p ∈ orderedPairs θ :=
    (measurePreserving_fst.quasiMeasurePreserving.ae hc).and
      ((measurePreserving_snd.quasiMeasurePreserving.ae hz).and
        (he.quasiMeasurePreserving.ae hz))
  have hmove (n : ℤ) : MeasurePreserving (moveField n 0 0) P.toMeasure P.toMeasure := by
    obtain ⟨σ,hσ,h⟩ := hp
    exact ⟨(moveField _ _ _).measurable,congrArg ProbabilityMeasure.toMeasure
      (move_law hσ h n 0 0)⟩
  have htrans : ((μ.prod volume).restrict (levelsInUnit Prod.snd)).map
      (fun p => levelPair (outputPair ht p.1) (p.2 - d p.1)) = shockIntensity ν := by
    refine shockIntensity_evolution measurable_snd he hd ?_ ?_
    · exact hh.mono fun p h => ⟨properGap_of_ordered hθ h.2.1,properGap_of_ordered hθ h.2.2⟩
    · intro n
      refine ⟨_,(hmove n).prod (hs n),?_⟩
      filter_upwards [hh] with p h
      refine ⟨rfl,?_⟩
      obtain ⟨g,z⟩ := p
      simp only [outputPair,d,Prod.map_apply,slab_move]
      exact pinnedUpdate_shift h.1 ht h.2.1 n
  rw [← (markedInput_preserving (ν := ν) hp ht).map_eq,
    Measure.map_map measurable_evolveFrame (markedInput_preserving (ν := ν) hp ht).measurable]
  refine Eq.trans (Measure.map_congr ?_) htrans
  apply ae_restrict_of_ae
  have hu : ∀ᵐ p ∂μ.prod (volume : Measure ℝ),
      GlobalParabolicBound (landscapeValue p.1.1) (C p.1.1) ∧
      p.1.2 ∈ orderedPairs θ ∧ outputPair ht p.1 ∈ orderedPairs θ :=
    Measure.quasiMeasurePreserving_fst.ae hh
  filter_upwards [hu] with p h
  exact evolveFrame_levelPair h.1 ht h.2.1 (properGap_of_ordered hθ h.2.1)
    (properGap_of_ordered hθ h.2.2) p.2

end Shocks
end
