import Shocks.TripleRotation
import Shocks.UniformScale

/-! A random direction is sampled by normalizing an independent
isotropic Gaussian. Its projection on any fixed nonzero vector is uniform. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0} {f : ℝ → ℝ≥0∞}

theorem axis_eval_law (ht : 0 < T) :
    HasLaw (fun w : WienerTriple => (w.1 T,radialWiener w T))
      (stripLaw (entranceDensity T)) tripleWiener :=
  (axisRadius_law ht).comp (tripleEval_law T).hasLaw

theorem radial_positive (ht : 0 < T) : ∀ᵐ w ∂tripleWiener, 0 < radialWiener w T := by
  have h := axis_eval_law ht
  have hp := stripLaw_positive (entranceDensity T)
  rw [← h.map_eq] at hp
  exact (ae_map_iff h.aemeasurable (measurableSet_lt measurable_const measurable_snd)).mp hp

def projection (p q : TripleReal) := dotTriple p q / lengthTriple q

theorem measurable_projection : Measurable (Function.uncurry projection) := by
  unfold Function.uncurry projection dotTriple lengthTriple radial
  fun_prop

theorem projection_uniform (hf : Measurable f) {p : TripleReal} (hp : 0 < lengthTriple p) :
    (∫⁻ v, f (projection p (tripleEval 1 v)) ∂tripleWiener) =
      driverMean (fun z => f z.1) (lengthTriple p) := by
  obtain ⟨R,hR,hr,he⟩ := align_triple p
  let g := fun z : ℝ × ℝ => f (lengthTriple p * z.1 / z.2)
  have hg : Measurable g := by unfold g; fun_prop
  have h := (axis_eval_law (T := 1) zero_lt_one).comp hR.hasLaw
  refine Eq.trans ?_ ((h.lintegral_comp hg.aemeasurable).trans (direction_integral hp hf))
  apply lintegral_congr
  intro v
  change f (dotTriple p (tripleEval 1 v) / radialWiener v 1) =
    f (lengthTriple p * (R v).1 1 / radialWiener (R v) 1)
  rw [he,hr]

theorem projection_rotate (hf : Measurable f) {q : TripleReal} (hq : 0 < lengthTriple q)
    (T : ℝ≥0) {H : WienerPath → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ w, H (radialWiener w) * f (projection (tripleEval T w) q) ∂tripleWiener) =
      ∫⁻ w, H (radialWiener w) * f (w.1 T) ∂tripleWiener := by
  obtain ⟨R,hR,hr,he⟩ := align_triple q
  have hm : Measurable (fun w : WienerTriple => H (radialWiener w) * f (w.1 T)) :=
    (hh.comp measurable_radialWiener).mul (hf.comp ((ContinuousMap.measurable_eval _).comp measurable_fst))
  rw [← hR.lintegral_comp hm]
  apply lintegral_congr
  intro w
  have he' : dotTriple (tripleEval T w) q = dotTriple q (tripleEval T w) := by
    unfold dotTriple
    ring
  rw [hr,projection,he',← he,mul_div_cancel_left₀ _ hq.ne']

/-- The first coordinate is conditionally uniform even with a test of
the entire radial path. -/
theorem radial_uniform (hf : Measurable f) (ht : 0 < T)
    {H : WienerPath → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ w, H (radialWiener w) * f (w.1 T) ∂tripleWiener) =
      ∫⁻ w, H (radialWiener w) *
        driverMean (fun z => f z.1) (radialWiener w T) ∂tripleWiener := by
  let G := fun v w => H (radialWiener w) * f (projection (tripleEval T w) (tripleEval 1 v))
  have hm : Measurable (Function.uncurry G) :=
    ((hh.comp measurable_radialWiener).comp measurable_snd).mul
      ((hf.comp measurable_projection).comp
        (((tripleEval_law T).measurable.comp measurable_snd).prodMk
          ((tripleEval_law 1).measurable.comp measurable_fst)))
  calc
    _ = ∫⁻ v, ∫⁻ w, G v w ∂tripleWiener ∂tripleWiener := by
      have hc (c : ℝ≥0∞) : c = ∫⁻ _ : WienerTriple, c ∂tripleWiener := by simp
      refine (hc _).trans ?_
      apply lintegral_congr_ae
      filter_upwards [radial_positive (T := 1) zero_lt_one] with v hv
      exact (projection_rotate hf (q := tripleEval 1 v) hv T hh).symm
    _ = _ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [radial_positive ht] with w hw
      have hm' : Measurable (fun v => f (projection (tripleEval T w) (tripleEval 1 v))) :=
        ((hf.comp measurable_projection).comp (measurable_const.prodMk (tripleEval_law 1).measurable))
      unfold G
      rw [lintegral_const_mul _ hm',projection_uniform hf (p := tripleEval T w) hw]
      rfl

end Shocks
end
