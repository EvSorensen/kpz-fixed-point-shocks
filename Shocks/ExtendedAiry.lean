import Shocks.FlatCDF
import PathLaws.LastPassage.AiryKernelGaussianComplement

/-!
# The extended Airy kernel

Compare the two spectral branches used by PathLaws with the positive spectrum
minus the Gaussian complement used by KPZ.AiryTwo in ballistic-kpz-lean.
-/

open MeasureTheory PathLaws Set
noncomputable section
namespace Shocks

def verticalAi (x : ℝ) : ℝ :=
  (∫ t : ℝ, Complex.exp ((1 + (t : ℂ) * Complex.I) ^ 3 / 3 -
    (x : ℂ) * (1 + (t : ℂ) * Complex.I)) / (2 * (Real.pi : ℂ))).re

theorem verticalAi_eq (x : ℝ) : verticalAi x = physicalAiryProfile x := by
  have hi : Integrable (fun t : ℝ => Complex.exp ((1 + (t : ℂ) * Complex.I) ^ 3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))) := by
    convert integrable_airyVertical x zero_lt_one using 1
    ext t
    simp [airyVertical,airyEntire,div_eq_inv_mul]
  unfold verticalAi physicalAiryProfile
  rw [integral_div,show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re,div_eq_inv_mul]
  congr 1
  exact (integral_re hi).symm

def extendedAiry (x y u v : ℝ) : ℝ :=
  (∫ s in Ici (0 : ℝ), Real.exp ((y-x)*s) * verticalAi (u+s) * verticalAi (v+s)) -
    if x < y then
      Real.exp (-((u-v)^2)/(4*(y-x)) - (y-x)*(u+v)/2 + (y-x)^3/12) /
        Real.sqrt (4*Real.pi*(y-x))
    else 0

theorem extendedAiry_eq (x y u v : ℝ) :
    extendedAiry x y u v = physicalAirySpectralKernel (y-x) u v := by
  unfold extendedAiry physicalAirySpectralKernel
  simp_rw [verticalAi_eq]
  by_cases h : x < y
  · have hp := sub_pos.mpr h
    simp only [h,hp,↓reduceIte]
    rw [div_eq_inv_mul (Real.exp _)]
    exact (physical_airyContour_positive_clock_closed hp u v).2.2.2
  · simp only [h,mt sub_pos.mp h,↓reduceIte,sub_zero,integral_Ici_eq_integral_Ioi]

variable {k : ℕ}

def extendedCDF (t h : Fin k → ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
    ∫ z : Fin m → Fin k × ℝ,
      (Matrix.of fun i j => extendedAiry (t (z i).1) (t (z j).1) (z i).2 (z j).2).det
        ∂Measure.pi (fun _ => ((Measure.count : Measure (Fin k)).prod volume).restrict
          {v | h v.1 < v.2})

theorem extendedCDF_eq (t h : Fin k → ℝ) (a : ℝ) (ha : ∀ i, a ≤ h i) :
    extendedCDF t h = physicalAiryGapSeries t h a := by
  let S : Set (Fin k × ℝ) := {v | h v.1 < v.2}
  have hs : MeasurableSet S :=
    measurableSet_lt ((measurable_of_countable h).comp measurable_fst) measurable_snd
  let μ := (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a))
  have hr : μ.restrict S = ((Measure.count : Measure (Fin k)).prod volume).restrict S := by
    have hp := Measure.prod_restrict (μ := (Measure.count : Measure (Fin k)))
      (ν := volume) univ (Ioi a)
    rw [Measure.restrict_univ] at hp
    unfold μ
    rw [hp,Measure.restrict_restrict_of_subset]
    exact fun v hv => ⟨mem_univ _,lt_of_le_of_lt (ha _) hv⟩
  unfold extendedCDF physicalAiryGapSeries
  apply tsum_congr
  intro m
  congr 1
  let A := univ.pi (fun _ : Fin m => S)
  have hA : MeasurableSet A := MeasurableSet.pi (Set.to_countable _) fun _ _ => hs
  have he := Measure.restrict_pi_pi (fun _ : Fin m => μ) (fun _ => S)
  simp_rw [hr] at he
  rw [← he,← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    have h' (i : Fin m) : h (z i).1 < (z i).2 := hz i (mem_univ _)
    simp only [physicalAiryGapKernel,h',and_self,↓reduceIte,extendedAiry_eq]
  · rw [indicator_of_notMem hz]
    have hn : ¬ ∀ i, h (z i).1 < (z i).2 := fun hf => hz fun i _ => hf i
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [physicalAiryGapKernel,hi]).symm

end Shocks
end
