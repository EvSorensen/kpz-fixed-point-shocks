import Shocks.TripleRestart

/-! Finite-dimensional distributions of the driftless Pitman transform. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {S : Finset ℝ≥0} {s : ℝ≥0} {g : ℝ≥0 → ℝ → ℝ≥0∞} {f : ℝ → ℝ≥0∞}

theorem pitman_positive (hs : 0 < s) : ∀ᵐ w ∂wiener, 0 < pitmanPath w s := by
  let A := {z : ℝ × ℝ | |z.1| < z.2}
  have ha : MeasurableSet A := measurableSet_lt continuous_fst.abs.measurable measurable_snd
  have hp : ∀ᵐ z ∂stripLaw (entranceDensity s), z ∈ A :=
    withDensity_absolutelyContinuous (volume.restrict A) (fun z => entranceDensity s z.2)
      (show volume.restrict A Aᶜ = 0 from ae_restrict_mem ha)
  have he := pitman_entrance_law hs
  rw [← he.map_eq] at hp
  exact ((ae_map_iff he.aemeasurable ha).mp hp).mono
    fun w hw => (abs_nonneg (w s)).trans_lt hw

theorem history_insert {a : ℝ≥0} (ha : a ∉ S) (g : ℝ≥0 → ℝ → ℝ≥0∞) (w : WienerPath)
    (v : ℝ≥0∞) :
    historyWeight (insert a S) g w * v = historyWeight S g w * (g a (w a) * v) := by
  rw [historyWeight,Finset.prod_insert ha,mul_assoc,mul_left_comm]
  rfl

theorem pitman_radial_step {a T : ℝ≥0} (ha : 0 < a) (ht : 0 < T)
    (hS : ∀ t ∈ S, 0 < t ∧ t < a)
    (hg : ∀ t, Measurable (g t)) (hf : Measurable f) :
    (∫⁻ w, historyWeight (insert a S) g (pitmanPath w) *
      f (pitmanPath w (a+T)) ∂wiener) =
      ∫⁻ w, historyWeight S g (pitmanPath w) *
        (g a (pitmanPath w a) * radialNext T f (pitmanPath w a)) ∂wiener := by
  have hn : a ∉ S := fun h => lt_irrefl _ (hS a h).2
  have hle : ∀ t ∈ insert a S, t ≤ a := by
    intro t h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact le_rfl
    · exact (hS t h).2.le
  let F := fun p : ℝ × ℝ => f p.2
  have hF : Measurable F := hf.comp measurable_snd
  have hm := measurable_pitmanNext T hF
  have hk : Measurable (fun p : ℝ × ℝ => g a p.2 * pitmanNext T F p) :=
    ((hg a).comp measurable_snd).mul hm
  refine (pitman_restart_integral hle hg hF T).trans ?_
  simp_rw [history_insert hn]
  refine (pitman_history_uniform ha hS hg hk).trans ?_
  simp only [driverMean_weight hm]
  apply lintegral_congr_ae
  filter_upwards [pitman_positive ha] with w hw
  rw [radialNext_pitman ht hw hf]

theorem pitman_radial_finite (hs : 0 < s) (hS : ∀ t ∈ S, 0 < t ∧ t < s)
    (hg : ∀ t, Measurable (g t)) (hf : Measurable f) :
    (∫⁻ w, historyWeight S g (pitmanPath w) * f (pitmanPath w s) ∂wiener) =
      ∫⁻ w, historyWeight S g (radialWiener w) * f (radialWiener w s) ∂tripleWiener := by
  induction S using Finset.induction_on_max generalizing s f with
  | empty =>
    simp only [historyWeight,Finset.prod_empty,one_mul]
    have hm : Measurable (fun z : ℝ × ℝ => f z.2) := hf.comp measurable_snd
    have hl := (axisRadius_law hs).comp (tripleEval_law s).hasLaw
    exact ((pitman_entrance_law hs).lintegral_comp hm.aemeasurable).trans
      (hl.lintegral_comp hm.aemeasurable).symm
  | insert a S ha ih =>
    obtain ⟨ha₀,has⟩ := hS a (Finset.mem_insert_self _ _)
    have hS' (t) (ht : t ∈ S) : 0 < t ∧ t < a :=
      ⟨(hS t (Finset.mem_insert_of_mem ht)).1,ha t ht⟩
    have hn : a ∉ S := fun h => lt_irrefl _ (ha a h)
    let T := s-a
    have ht : 0 < T := tsub_pos_of_lt has
    have he : a+T = s := add_tsub_cancel_of_le has.le
    have hle : ∀ t ∈ insert a S, t ≤ a := by
      intro t h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact le_rfl
      · exact (ha t h).le
    rw [← he,pitman_radial_step ha₀ ht hS' hg hf,radial_restart_integral hle hg hf]
    simp_rw [history_insert hn]
    exact ih ha₀ hS' ((hg a).mul (measurable_radialNext T hf))

end Shocks
end
