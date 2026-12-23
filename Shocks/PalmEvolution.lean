import Shocks.Palm

/-! Conservation of the law of the level mark for a stationary evolution.
The level coordinate is relative to the height difference at the origin.
The change of origin between times is a random translation of Lebesgue measure. -/

open MeasureTheory Set Filter
noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {ν : Measure InitialPair} {F G : Ω → InitialPair} {d : Ω → ℝ}

def levelsInUnit (F : Ω → InitialPair) : Set (Ω × ℝ) :=
  {p | ⌊levelPoint (F p.1) p.2⌋ = 0}

theorem measurableSet_levelsInUnit (hf : Measurable F) : MeasurableSet (levelsInUnit F) :=
  ((hf.comp measurable_fst).prodMk measurable_snd) measurableSet_unitLevels

theorem level_mark_law (hg : MeasurePreserving G μ ν) (hd : Measurable d) :
    ((μ.prod volume).restrict {p | ⌊levelPoint (G p.1) (p.2 - d p.1)⌋ = 0}).map
      (fun p => levelPair (G p.1) (p.2 - d p.1)) = shockIntensity ν := by
  have h := level_preserving hg hd
  unfold shockIntensity
  rw [← h.map_eq,Measure.restrict_map h.measurable measurableSet_unitLevels,
    Measure.map_map measurable_levelPair h.measurable]
  rfl

set_option maxHeartbeats 600000 in
/-- A level crossing selected at the input and followed to the output
has the same intensity law as a crossing selected at the output. No
hypothesis about a bound or a moment of the displacement is needed. -/
theorem shockIntensity_evolution (hf : Measurable F)
    (hg : MeasurePreserving G μ ν) (hd : Measurable d)
    (hp : ∀ᵐ ω ∂μ, ProperGap (F ω) ∧ ProperGap (G ω))
    (hshift : ∀ n : ℤ, ∃ τ : Ω → Ω, MeasurePreserving τ μ μ ∧ ∀ᵐ ω ∂μ,
      F (τ ω) = pairAt n (F ω) ∧ G (τ ω) = pairAt n (G ω) ∧
      d (τ ω) = d ω + gapAt (G ω) n - gapAt (F ω) n) :
    ((μ.prod volume).restrict (levelsInUnit F)).map
      (fun p => levelPair (G p.1) (p.2 - d p.1)) = shockIntensity ν := by
  let x := fun p : Ω × ℝ => levelPoint (F p.1) p.2
  let y := fun p : Ω × ℝ => levelPoint (G p.1) (p.2 - d p.1)
  let W := fun p : Ω × ℝ => levelPair (G p.1) (p.2 - d p.1)
  have hx : Measurable x :=
    measurable_levelPoint.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have ht := level_preserving hg hd
  have hy : Measurable y := measurable_levelPoint.comp (f := fun p : Ω × ℝ => (G p.1,p.2-d p.1)) ht.measurable
  have hw : Measurable W := measurable_levelPair.comp (f := fun p : Ω × ℝ => (G p.1,p.2-d p.1)) ht.measurable
  refine Eq.trans (marked_transport (μ := μ.prod volume) hx hy hw ?_) (level_mark_law hg hd)
  intro n
  obtain ⟨τ,hτ,he⟩ := hshift n
  have hm : Measurable (fun ω => gapAt (F ω) n) :=
    ((ContinuousMap.measurable_eval _).comp hf.snd).sub
      ((ContinuousMap.measurable_eval _).comp hf.fst)
  refine ⟨_,level_preserving hτ hm,?_⟩
  have hh : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), (ProperGap (F p.1) ∧ ProperGap (G p.1)) ∧
      F (τ p.1) = pairAt n (F p.1) ∧ G (τ p.1) = pairAt n (G p.1) ∧
      d (τ p.1) = d p.1 + gapAt (G p.1) n - gapAt (F p.1) n :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae (hp.and he)
  filter_upwards [hh] with p h
  obtain ⟨⟨hF,hG⟩,h₁,h₂,h₃⟩ := h
  dsimp only [x,y,W]
  rw [h₁,h₂,h₃,show p.2 - gapAt (F p.1) n -
    (d p.1 + gapAt (G p.1) n - gapAt (F p.1) n) = p.2 - d p.1 - gapAt (G p.1) n by ring]
  exact ⟨hF.levelPoint_shift _ _,hG.levelPoint_shift _ _,hG.levelPair_shift _ _⟩

end Shocks
end
