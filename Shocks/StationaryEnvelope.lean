import Shocks.Envelope

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

/-- Uniform error bands are closed in the compact-open topology, even though
the supremum is taken over the whole real line. -/
def band (d ε R : ℝ) : Set C(ℝ, ℝ) :=
  {g | ∀ x, |g x - d*x| - ε*|x| ≤ R}

theorem closed_band (d ε R : ℝ) : IsClosed (band d ε R) := by
  unfold band
  simp only [ofPred_forall]
  exact isClosed_iInter (fun x =>
    isClosed_le (((continuous_eval_const x).sub continuous_const).abs.sub continuous_const)
      continuous_const)

variable [MeasurableSpace C(ℝ, ℝ)] [BorelSpace C(ℝ, ℝ)]
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d ε : ℝ} {V : Ω → C(ℝ, ℝ)} {c : ι → ℝ} {l : Filter ι}

/-- Finiteness almost surely, without an integrability requirement, suffices
to find a single band with arbitrarily large probability. -/
theorem band_tail (hv : AEMeasurable V P)
    (hb : ∀ᵐ ω ∂P, ∃ B, V ω ∈ band d ε B) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ n : ℕ, P (V ⁻¹' (band d ε n)ᶜ) < δ := by
  let S (n : ℕ) := V ⁻¹' (band d ε n)ᶜ
  have hm (n : ℕ) : NullMeasurableSet (S n) P :=
    hv.nullMeasurableSet_preimage (closed_band d ε n).measurableSet.compl
  have ha : Antitone S := by
    intro i j hij ω hw hi
    exact hw (fun x => le_trans (hi x) (Nat.cast_le.mpr hij))
  have hzero : P (⋂ i, S i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hb] with ω hω
    obtain ⟨B,hB⟩ := hω
    obtain ⟨n,hn⟩ := exists_nat_gt B
    intro h
    exact mem_iInter.mp h n (fun x => (hB x).trans hn.le)
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := S) hm ha ⟨0,measure_ne_top _ _⟩
  rw [hzero] at ht
  exact (ht.eventually (Iio_mem_nhds hδ)).exists

/-- Invariance of the centered difference implies the envelope estimate in
Lemma 5.4. Versions may depend on time and the exceptional set may vary. -/
theorem stationary_envelope {J : ι → Ω → ℝ → ℝ} (hv : AEMeasurable V P)
    (hb : ∀ᵐ ω ∂P, ∃ B, V ω ∈ band d ε B)
    (hid : ∀ᶠ i in l, ∃ W : Ω → C(ℝ, ℝ), IdentDistrib W V P P ∧
      ∀ᵐ ω ∂P, ∀ x, J i ω x - J i ω 0 = W ω x)
    (hc : Tendsto c l (𝓝 0)) (hc' : ∀ᶠ i in l, 0 ≤ c i) :
    TendstoInMeasure P (fun i ω => c i * envelope d ε (J i ω)) l 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨n,hn⟩ := band_tail hv hb hδ
  have ht : ∀ᶠ i in l, c i * n < r := by
    have h := hc.mul_const (n : ℝ)
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds hr)
  filter_upwards [hid,ht,hc'] with i hi hi' hci
  obtain ⟨W,hw,he⟩ := hi
  have heq : P (W ⁻¹' (band d ε n)ᶜ) = P (V ⁻¹' (band d ε n)ᶜ) := by
    have hs := (closed_band d ε n).measurableSet.compl
    rw [← Measure.map_apply_of_aemeasurable hw.aemeasurable_fst hs,hw.map_eq,
      Measure.map_apply_of_aemeasurable hv hs]
  refine (measure_mono_ae ?_).trans (heq.trans_lt hn).le
  filter_upwards [he] with ω hω
  intro hbad hmem
  have hu (x : ℝ) : |J i ω x - J i ω 0 - d*x| - ε*|x| ≤ n := by
    rw [hω x]
    exact hmem x
  have hlo : 0 ≤ envelope d ε (J i ω) := by
    have hle := le_ciSup (f := fun x => |J i ω x - J i ω 0 - d*x| - ε*|x|)
      (show BddAbove (range _) from ⟨(n:ℝ),by rintro _ ⟨x,rfl⟩; exact hu x⟩) 0
    simpa [envelope] using hle
  have hhi : envelope d ε (J i ω) ≤ n := ciSup_le hu
  change r ≤ |c i * envelope d ε (J i ω)| at hbad
  rw [abs_of_nonneg (mul_nonneg hci hlo)] at hbad
  exact hi'.not_ge (hbad.trans (mul_le_mul_of_nonneg_left hhi hci))

end Shocks
