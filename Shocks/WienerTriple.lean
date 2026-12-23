import Shocks.RadialTransition
import StationaryHorizon.WienerRotation

/-! Two successive planar rotations align any fixed vector with
the first coordinate. They act on the entire Wiener triple. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

abbrev WienerTriple := WienerPath × WienerPair
abbrev tripleWiener := wiener.prod doubleWiener

def tripleEval (t : ℝ≥0) (w : WienerTriple) : TripleReal := (w.1 t,w.2.1 t,w.2.2 t)

theorem tripleEval_law (t : ℝ≥0) :
    MeasurePreserving (tripleEval t) tripleWiener (tripleGaussian t) := by
  have he : MeasurePreserving (fun w : WienerPath => w t) wiener (gaussianReal 0 t) :=
    ⟨ContinuousMap.measurable_eval _,(DL.standardWienerPathLaw_isBrownian.hasLaw_eval t).map_eq⟩
  exact he.prod (he.prod he)

def radialWiener (w : WienerTriple) : WienerPath :=
  ⟨fun t => radial (w.1 t) (w.2.1 t) (w.2.2 t),by unfold radial; fun_prop⟩

theorem measurable_radialWiener : Measurable radialWiener :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_axisRadius.snd.comp (tripleEval_law t).measurable

theorem plane_coefficients (x y : ℝ) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ a*x+b*y = √(x^2+y^2) ∧ -b*x+a*y = 0 ∧
      a*√(x^2+y^2) = x ∧ b*√(x^2+y^2) = y := by
  rcases eq_or_lt_of_le (show 0 ≤ x^2+y^2 by positivity) with h|h
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨1,0,by simp [hx,hy]⟩
  have hn := (sqrt_pos.mpr h).ne'
  refine ⟨x / √(x^2+y^2), y / √(x^2+y^2),?_,?_,?_,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn⟩
  · rw [div_pow,div_pow,← add_div,sq_sqrt h.le,div_self h.ne']
  · field_simp
    rw [sq_sqrt h.le]
  · ring

def rotateYZ (a b : ℝ) (w : WienerTriple) : WienerTriple :=
  (w.1,wienerLine a b w.2,wienerLine (-b) a w.2)

def rotateXY (a b : ℝ) (w : WienerTriple) : WienerTriple :=
  (wienerLine a b (w.1,w.2.1),wienerLine (-b) a (w.1,w.2.1),w.2.2)

theorem rotateYZ_law {a b : ℝ} (h : a^2+b^2 = 1) :
    MeasurePreserving (rotateYZ a b) tripleWiener tripleWiener := by
  exact (MeasurePreserving.id wiener).prod
    (wiener_rotation (c := -b) (d := a) h (by rw [neg_sq,add_comm,h]) (by ring))

theorem rotateXY_law {a b : ℝ} (h : a^2+b^2 = 1) :
    MeasurePreserving (rotateXY a b) tripleWiener tripleWiener := by
  have ha := measurePreserving_prodAssoc wiener wiener wiener
  have hr := wiener_rotation (c := -b) (d := a) h (by rw [neg_sq,add_comm,h]) (by ring)
  exact ha.comp ((hr.prod (MeasurePreserving.id wiener)).comp ha.symm)

end Shocks
end
