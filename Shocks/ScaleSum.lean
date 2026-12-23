import Shocks.RightModel
import Shocks.RadialScore
import StationaryHorizon.ExitBlock

/-! The spatial factor two and the height factor 1/√2 on a single wing. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

def scaleTriple := Prod.map (unitScale 2) (Prod.map (unitScale 2) (unitScale 2))

theorem scaleTriple_law : MeasurePreserving scaleTriple tripleWiener tripleWiener := by
  have h := unitScale_preserves (show (0:ℝ≥0) < 2 by norm_num)
  exact h.prod (h.prod h)

theorem radius_rescale (θ : ℝ) (p : WienerTriple) :
    unitScale 2 (driftRadius (√2*θ) p) = driftRadius (2*θ) (scaleTriple p) := by
  ext t
  change (√((2:ℝ≥0):ℝ))⁻¹ * radial (p.1 (2*t) + √2*θ*((2*t:ℝ≥0):ℝ)) (p.2.1 (2*t)) (p.2.2 (2*t)) =
    radial ((√((2:ℝ≥0):ℝ))⁻¹*p.1 (2*t) + 2*θ*t)
      ((√((2:ℝ≥0):ℝ))⁻¹*p.2.1 (2*t)) ((√((2:ℝ≥0):ℝ))⁻¹*p.2.2 (2*t))
  rw [NNReal.coe_mul,NNReal.coe_ofNat,← radial_scale _ _ _ (by positivity)]
  congr 1
  field_simp

theorem radius_rescale_law (θ : ℝ) :
    MeasurePreserving (unitScale 2) (tripleWiener.map (driftRadius (√2*θ)))
      (tripleWiener.map (driftRadius (2*θ))) := by
  have h := (unitScale_preserves (show (0:ℝ≥0)<2 by norm_num)).measurable
  refine ⟨h,?_⟩
  have he : unitScale 2 ∘ driftRadius (√2*θ) = driftRadius (2*θ) ∘ scaleTriple :=
    funext (radius_rescale θ)
  rw [Measure.map_map h (measurable_driftRadius _),he,
    ← Measure.map_map (measurable_driftRadius _) scaleTriple_law.measurable,scaleTriple_law.map_eq]

def scaleSum (p : WienerPair) := unitScale 2 (p.1+p.2)

theorem scaleSum_law (θ : ℝ) :
    MeasurePreserving scaleSum (wiener.prod (tripleWiener.map (driftRadius (√2*θ))))
      (halfShockLaw θ) := by
  have hs := unitScale_preserves (show (0:ℝ≥0)<2 by norm_num)
  have hr := radius_rescale_law θ
  let add := fun p : WienerPair => p.1+p.2
  have hm : Measurable add := measurable_fst.add measurable_snd
  have h : MeasurePreserving add (wiener.prod (tripleWiener.map (driftRadius (2*θ))))
      (halfShockLaw θ) := by
    refine ⟨hm,?_⟩
    have he := Measure.map_prod_map wiener tripleWiener measurable_id (measurable_driftRadius (2*θ))
    rw [Measure.map_id] at he
    rw [he,Measure.map_map hm (measurable_id.prodMap (measurable_driftRadius _))]
    rfl
  have he : scaleSum = add ∘ Prod.map (unitScale 2) (unitScale 2) := by
    funext p
    ext t
    simp [scaleSum,unitScale,add,mul_add]
  rw [he]
  exact h.comp (hs.prod hr)

end Shocks
end
