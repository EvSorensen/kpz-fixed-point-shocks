import Shocks.TripleRotation
import Shocks.PitmanHistory

/-! Restart three independent Wiener paths at a common time. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

theorem regroup_pairs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have hs : MeasurePreserving Prod.swap (b.prod c) (c.prod b) := Measure.measurePreserving_swap
  have hm := (measurePreserving_prodAssoc c b d).comp
    ((hs.prod (MeasurePreserving.id d)).comp (measurePreserving_prodAssoc b c d).symm)
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.comp
    (((MeasurePreserving.id a).prod hm).comp (measurePreserving_prodAssoc a b (c.prod d)))

def restartTriple (s : ℝ≥0) (z : WienerTriple × WienerTriple) : WienerTriple :=
  (restartAt s (z.1.1,z.2.1),restartAt s (z.1.2.1,z.2.2.1),restartAt s (z.1.2.2,z.2.2.2))

theorem restartTriple_law (s : ℝ≥0) :
    MeasurePreserving (restartTriple s) (tripleWiener.prod tripleWiener) tripleWiener := by
  have h := restartAt_law s
  have hh := (h.prod h).comp (regroup_pairs wiener wiener wiener wiener)
  exact (h.prod hh).comp (regroup_pairs wiener doubleWiener wiener doubleWiener)

theorem triple_zero : ∀ᵐ w ∂tripleWiener, tripleEval 0 w = 0 := by
  have h : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  have hh : ∀ᵐ p ∂doubleWiener, p.1 0 = 0 ∧ p.2 0 = 0 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae h).and
      (measurePreserving_snd.quasiMeasurePreserving.ae h)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h,
    measurePreserving_snd.quasiMeasurePreserving.ae hh] with w h₁ h₂
  exact Prod.ext h₁ (Prod.ext h₂.1 h₂.2)

theorem restartTriple_before (z : WienerTriple × WienerTriple) {s t : ℝ≥0} (ht : t ≤ s) :
    radialWiener (restartTriple s z) t = radialWiener z.1 t := by
  simp [radialWiener,restartTriple,restartAt,min_eq_left ht,tsub_eq_zero_of_le ht]

theorem restartTriple_after (w v : WienerTriple) (hv : tripleEval 0 v = 0) (s T : ℝ≥0) :
    radialWiener (restartTriple s (w,v)) (s+T) =
      lengthTriple (tripleEval s w + tripleEval T v) := by
  have h₁ : v.1 0 = 0 := congrArg Prod.fst hv
  have h₂ : v.2.1 0 = 0 := congrArg (fun p => p.2.1) hv
  have h₃ : v.2.2 0 = 0 := congrArg (fun p => p.2.2) hv
  simp [radialWiener,restartTriple,restartAt,h₁,h₂,h₃,lengthTriple,tripleEval]

theorem radial_restart_integral {s : ℝ≥0} {S : Finset ℝ≥0} {g : ℝ≥0 → ℝ → ℝ≥0∞}
    {f : ℝ → ℝ≥0∞} (hs : ∀ t ∈ S, t ≤ s) (hg : ∀ t, Measurable (g t))
    (hf : Measurable f) (T : ℝ≥0) :
    (∫⁻ w, historyWeight S g (radialWiener w) * f (radialWiener w (s+T)) ∂tripleWiener) =
      ∫⁻ w, historyWeight S g (radialWiener w) *
        radialNext T f (radialWiener w s) ∂tripleWiener := by
  let H := fun w => historyWeight S g (radialWiener w) * f (radialWiener w (s+T))
  have hm : Measurable H :=
    ((measurable_historyWeight S hg).comp measurable_radialWiener).mul
      (hf.comp ((ContinuousMap.measurable_eval _).comp measurable_radialWiener))
  change (∫⁻ w, H w ∂tripleWiener) = _
  rw [← (restartTriple_law s).lintegral_comp hm,lintegral_prod (fun p => H (restartTriple s p))
    (hm.comp (restartTriple_law s).measurable).aemeasurable]
  apply lintegral_congr
  intro w
  have hm' : Measurable (fun v => f (lengthTriple (tripleEval s w + tripleEval T v))) :=
    hf.comp (measurable_lengthTriple.comp (measurable_const.add (tripleEval_law T).measurable))
  change _ = _ * radialNext T f (lengthTriple (tripleEval s w))
  rw [← radialNext_vector hf,← lintegral_const_mul _ hm']
  apply lintegral_congr_ae
  filter_upwards [triple_zero] with v hv
  unfold H
  rw [restartTriple_after w v hv]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  rw [restartTriple_before _ (hs t ht)]

end Shocks
end
