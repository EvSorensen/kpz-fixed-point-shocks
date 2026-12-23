import Shocks.PitmanHistory
import StationaryHorizon.Tilt

/-! Change of drift for a nonnegative observable depending only on
the Brownian path through a fixed positive time. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

def slopePath (a : ℝ) (w : WienerPath) : WienerPath :=
  ⟨fun t => w t + a*(t:ℝ),by fun_prop⟩

theorem measurable_slopePath (a : ℝ) : Measurable (slopePath a) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t).add measurable_const

local notation "Seg[" T "]" => C(Icc (0 : ℝ) (T : ℝ), ℝ)

def extendSegment (T : ℝ≥0) (p : Seg[T]) : WienerPath :=
  ⟨fun t => p ⟨min (t:ℝ) T,le_min t.2 T.2,min_le_right _ _⟩,by fun_prop⟩

theorem measurable_extendSegment (T : ℝ≥0) : Measurable (extendSegment T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

theorem wiener_tilt_integral {T : ℝ≥0} (ht : 0 < T) (a : ℝ)
    {H : WienerPath → ℝ≥0∞} (hm : Measurable H)
    (hH : ∀ w v : WienerPath, EqOn w v (Iic T) → H w = H v) :
    (∫⁻ w, H (slopePath a w) ∂wiener) =
      ∫⁻ w, H w * tiltWeight T a (w T) ∂wiener := by
  let X := brownianChamberPath T 0
  let F := H ∘ extendSegment T
  let r := fun p : Seg[T] => tiltWeight T a (p (endTime T))
  have hX : Measurable X := measurable_chamberPath T
  have hf : Measurable F := hm.comp (measurable_extendSegment T)
  have hr : Measurable r := (measurable_tiltWeight T a).comp (ContinuousMap.measurable_eval _)
  have ha : Measurable (addSlope T a) := by unfold addSlope; fun_prop
  have h₁ (w : WienerPath) : F (X w) = H w := by
    apply hH
    intro t h
    have h' : (t:ℝ) ≤ T := h
    simp [extendSegment,X,brownianChamberPath,min_eq_left h']
    rfl
  have h₂ (w : WienerPath) : F (addSlope T a (X w)) = H (slopePath a w) := by
    apply hH
    intro t h
    have h' : (t:ℝ) ≤ T := h
    simp [slopePath,extendSegment,X,brownianChamberPath,addSlope,min_eq_left h']
    rfl
  have h₃ (w : WienerPath) : r (X w) = tiltWeight T a (w T) := by
    simp [r,X,brownianChamberPath,endTime]
    rfl
  have he := congrArg (fun μ => ∫⁻ p, F p ∂μ) (segment_tilt T ht a)
  change (∫⁻ p, F p ∂(wiener.map X).map (addSlope T a)) =
    ∫⁻ p, F p ∂(wiener.map X).withDensity r at he
  rw [lintegral_map hf ha,lintegral_map (show Measurable (fun p => F (addSlope T a p)) from
    hf.comp ha) hX,lintegral_withDensity_eq_lintegral_mul _ hr hf,lintegral_map (hr.mul hf) hX] at he
  simpa only [Pi.mul_apply,h₁,h₂,h₃,mul_comm] using he

end Shocks
end
