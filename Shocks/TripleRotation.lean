import Shocks.WienerTriple

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

def dotTriple (p q : TripleReal) := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def lengthTriple (p : TripleReal) := radial p.1 p.2.1 p.2.2

theorem length_sq (p : TripleReal) : lengthTriple p ^ 2 = dotTriple p p := by
  unfold lengthTriple radial dotTriple
  rw [sq_sqrt (by positivity)]
  ring

theorem length_add_sq (p q : TripleReal) :
    lengthTriple (p+q)^2 = lengthTriple p^2 + 2 * dotTriple p q + lengthTriple q^2 := by
  simp only [length_sq,dotTriple,Prod.fst_add,Prod.snd_add]
  ring

theorem plane_preserves (x y : ℝ) {a b : ℝ} (h : a^2+b^2 = 1) :
    (a*x+b*y)^2 + (-b*x+a*y)^2 = x^2+y^2 := by
  linear_combination (x^2+y^2)*h

theorem rotateYZ_radius {a b : ℝ} (h : a^2+b^2 = 1) (w : WienerTriple) :
    radialWiener (rotateYZ a b w) = radialWiener w := by
  ext t
  change radial (w.1 t) (a*w.2.1 t+b*w.2.2 t) (-b*w.2.1 t+a*w.2.2 t) = _
  unfold radialWiener radial
  simp only [ContinuousMap.coe_mk,add_assoc,plane_preserves _ _ h]

theorem rotateXY_radius {a b : ℝ} (h : a^2+b^2 = 1) (w : WienerTriple) :
    radialWiener (rotateXY a b w) = radialWiener w := by
  ext t
  change radial (a*w.1 t+b*w.2.1 t) (-b*w.1 t+a*w.2.1 t) (w.2.2 t) = _
  unfold radialWiener radial
  rw [plane_preserves _ _ h]
  rfl

/-- A fixed rotation of all three paths aligns an arbitrary vector with the first axis. -/
theorem align_triple (p : TripleReal) :
    ∃ R : WienerTriple → WienerTriple, MeasurePreserving R tripleWiener tripleWiener ∧
      (∀ w, radialWiener (R w) = radialWiener w) ∧
      ∀ w t, lengthTriple p * (R w).1 t = dotTriple p (tripleEval t w) := by
  obtain ⟨a,b,h,_,_,ha,hb⟩ := plane_coefficients p.2.1 p.2.2
  obtain ⟨c,d,k,_,_,hc,hd⟩ := plane_coefficients p.1 (√(p.2.1^2+p.2.2^2))
  have he : √(p.1^2+√(p.2.1^2+p.2.2^2)^2) = lengthTriple p := by
    simp only [sq_sqrt (by positivity : 0 ≤ p.2.1^2+p.2.2^2),lengthTriple,radial,add_assoc]
  rw [he] at hc hd
  refine ⟨rotateXY c d ∘ rotateYZ a b,(rotateXY_law k).comp (rotateYZ_law h),
    fun w => (rotateXY_radius k _).trans (rotateYZ_radius h w),?_⟩
  intro w t
  change lengthTriple p * (c*w.1 t+d*(a*w.2.1 t+b*w.2.2 t)) =
    p.1*w.1 t + p.2.1*w.2.1 t + p.2.2*w.2.2 t
  rw [mul_add,← mul_assoc,← mul_assoc,mul_comm _ c,hc,mul_comm _ d,hd,mul_add,
    ← mul_assoc,← mul_assoc,mul_comm _ a,ha,mul_comm _ b,hb,add_assoc]

theorem lengthTriple_nonneg (p : TripleReal) : 0 ≤ lengthTriple p := sqrt_nonneg _

theorem measurable_lengthTriple : Measurable lengthTriple :=
  measurable_axisRadius.snd

theorem radialNext_vector {f : ℝ → ℝ≥0∞} (hf : Measurable f) (p : TripleReal) (T : ℝ≥0) :
    (∫⁻ w, f (lengthTriple (p + tripleEval T w)) ∂tripleWiener) =
      radialNext T f (lengthTriple p) := by
  obtain ⟨R,hR,hr,he⟩ := align_triple p
  let g := fun q : TripleReal => f (radial (lengthTriple p + q.1) q.2.1 q.2.2)
  have hg : Measurable g := by unfold g radial; fun_prop
  change _ = ∫⁻ q, g q ∂tripleGaussian T
  rw [← ((tripleEval_law T).comp hR).lintegral_comp hg]
  apply lintegral_congr
  intro w
  let q := tripleEval T (R w)
  have hh : lengthTriple q = lengthTriple (tripleEval T w) :=
    DFunLike.congr_fun (hr w) T
  have hgq : g q = f (lengthTriple ((lengthTriple p,0,0)+q)) := by
    simp [g,lengthTriple]
  change _ = g q
  rw [hgq]
  congr 1
  have hsq : lengthTriple (p + tripleEval T w)^2 =
      lengthTriple ((lengthTriple p,0,0)+q)^2 := by
    rw [length_add_sq,length_add_sq,hh,← he w T,length_sq (lengthTriple p,0,0)]
    simp only [dotTriple,zero_mul,add_zero,pow_two]
    rfl
  nlinarith [lengthTriple_nonneg (p + tripleEval T w),
    lengthTriple_nonneg ((lengthTriple p,0,0)+q)]

end Shocks
end
