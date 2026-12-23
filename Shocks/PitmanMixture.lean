import Shocks.PitmanAngle

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {T : ℝ≥0} {s : Set ℝ} {r R : ℝ}

open scoped Classical in
theorem exchange_region (s : Set ℝ) (r R v : ℝ) :
    {u : ℝ | v ∈ stepRegion s r u R} ∩ Ioo (-r) r =
      if v ∈ s ∩ Ioo (-R) R then Ioo (-r) (cutEndpoint r R v) else ∅ := by
  classical
  ext u
  simp only [stepRegion,mem_inter_iff,mem_ofPred_eq,mem_Ioo,cutEndpoint]
  split_ifs with h
  · obtain ⟨hs,h₁,h₂⟩ := h
    rw [mem_Ioo,lt_min_iff]
    constructor
    · rintro ⟨⟨_,h₃,_⟩,h₄,h₅⟩
      exact ⟨h₄,h₅,by linarith⟩
    · rintro ⟨h₄,h₅,h₆⟩
      exact ⟨⟨hs,by linarith,h₂⟩,h₄,h₅⟩
  · simp only [notMem_empty,iff_false]
    rintro ⟨⟨hs,h₁,h₂⟩,h₃,h₄⟩
    exact h ⟨hs,by linarith,h₂⟩

/-- The unnormalized uniform mixture of the transition laws. This
identity eliminates the starting coordinate from the integrand. -/
theorem pitman_mixture (ht : 0 < T) (hr : 0 ≤ r) (hs : MeasurableSet s) (R : ℝ) :
    (∫⁻ u in Ioo (-r) r, wiener {w : WienerPath |
      u+w T ∈ s ∧ nextPitman r u (w T) (recordValue w T) < R}) =
    ∫⁻ v in s ∩ Ioo (-R) R, ∫⁻ y in Ioo |v| R, gaussianPDF r T y - gaussianPDF (-r) T y := by
  classical
  let A := {p : ℝ × ℝ | p.2 ∈ stepRegion s r p.1 R}
  let F := fun u v => gaussianPDF u T v - gaussianPDF u T R
  let f := fun u v => A.indicator (fun p => F p.1 p.2) (u,v)
  have hm : MeasurableSet A := by
    unfold A stepRegion
    exact (measurable_snd hs).inter
      ((measurableSet_lt ((measurable_const.add measurable_fst).sub_const R) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hf : Measurable (Function.uncurry f) := by
    apply Measurable.indicator _ hm
    unfold F gaussianPDF gaussianPDFReal
    fun_prop
  have he (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      wiener {w : WienerPath | u+w T ∈ s ∧ nextPitman r u (w T) (recordValue w T) < R} =
      ∫⁻ v, f u v := by
    rw [pitman_step_law ht hu.2.le hs,← lintegral_indicator
      (show MeasurableSet (stepRegion s r u R) from hs.inter measurableSet_Ioo)]
    apply lintegral_congr
    intro v
    by_cases h : v ∈ stepRegion s r u R
    · exact (indicator_of_mem h _).trans (indicator_of_mem (show (u,v) ∈ A from h) (fun p => F p.1 p.2)).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem (show (u,v) ∉ A from h) _).symm
  rw [setLIntegral_congr_fun measurableSet_Ioo he,lintegral_lintegral_swap hf.aemeasurable,
    ← lintegral_indicator (hs.inter measurableSet_Ioo)]
  apply lintegral_congr
  intro v
  let B := {u : ℝ | v ∈ stepRegion s r u R}
  have hb : MeasurableSet B := measurable_prodMk_right hm
  have hfv : (fun u => f u v) = B.indicator (fun u => F u v) := by
    funext u
    by_cases h : u ∈ B
    · exact (indicator_of_mem (show (u,v) ∈ A from h) _).trans (indicator_of_mem h (fun u => F u v)).symm
    · exact (indicator_of_notMem (show (u,v) ∉ A from h) _).trans (indicator_of_notMem h _).symm
  rw [hfv,lintegral_indicator hb,Measure.restrict_restrict hb]
  unfold B
  rw [exchange_region]
  split_ifs with h
  · rw [indicator_of_mem h]
    exact pitman_averaged_density T hr (abs_le.mpr ⟨h.2.1.le,h.2.2.le⟩)
  · rw [indicator_of_notMem h]
    simp

end Shocks
end
