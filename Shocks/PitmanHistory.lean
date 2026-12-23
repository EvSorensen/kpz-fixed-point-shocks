import Shocks.PitmanTransfer

/-! A finite set of earlier observation times is carried through each restart. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {F : ℝ × ℝ → ℝ≥0∞} {s T : ℝ≥0} {S : Finset ℝ≥0} {g : ℝ≥0 → ℝ → ℝ≥0∞}

def historyWeight (S : Finset ℝ≥0) (g : ℝ≥0 → ℝ → ℝ≥0∞) (w : WienerPath) :=
  ∏ t ∈ S, g t (w t)

theorem measurable_historyWeight (S : Finset ℝ≥0) (hg : ∀ t, Measurable (g t)) :
    Measurable (historyWeight S g) := by
  exact Finset.measurable_prod S fun i _ => (hg i).comp (ContinuousMap.measurable_eval i)

theorem pitman_restart_before (p : WienerPath × WienerPath) {t : ℝ≥0} (ht : t ≤ s) :
    pitmanPath (restartAt s p) t = pitmanPath p.1 t := by
  have he (u : ℝ≥0) (hu : u ≤ t) : restartAt s p u = p.1 u := by
    simp [restartAt,min_eq_left (hu.trans ht),tsub_eq_zero_of_le (hu.trans ht)]
  have hr : recordValue (restartAt s p) t = recordValue p.1 t := by
    unfold recordValue
    exact congrArg sSup (Set.EqOn.image_eq (fun u hu => he u hu))
  simp only [pitmanPath,ContinuousMap.coe_mk,hr,he t le_rfl]

theorem pitman_restart_step (w v : WienerPath) (hv : v 0 = 0) (s T : ℝ≥0) :
    (restartAt s (w,v) (s+T),pitmanPath (restartAt s (w,v)) (s+T)) =
      pitmanStep (pitmanPath w s) T (w s,v) := by
  have he (u : ℝ≥0) : restartAt s (w,v) (s+u) = w s + v u := by
    simp [restartAt,hv]
  have hz : restartAt s (w,v) s = w s := by simpa [hv] using he 0
  have ha : afterTime s (restartAt s (w,v)) = v := by
    ext u
    change restartAt s (w,v) (s+u) - restartAt s (w,v) s = _
    rw [he,hz,add_sub_cancel_left]
  rw [pitman_append,pitman_restart_before _ le_rfl,ha,hz,he]
  rfl

theorem pitman_restart_integral (hs : ∀ t ∈ S, t ≤ s)
    (hg : ∀ t, Measurable (g t)) (hf : Measurable F) (T : ℝ≥0) :
    (∫⁻ w, historyWeight S g (pitmanPath w) * F (w (s+T),pitmanPath w (s+T)) ∂wiener) =
      ∫⁻ w, historyWeight S g (pitmanPath w) *
        pitmanNext T F (w s,pitmanPath w s) ∂wiener := by
  let H := fun w : WienerPath => historyWeight S g (pitmanPath w) *
    F (w (s+T),pitmanPath w (s+T))
  have hm : Measurable H :=
    ((measurable_historyWeight S hg).comp continuous_pitmanPath.measurable).mul
      (hf.comp ((ContinuousMap.measurable_eval _).prodMk
        ((ContinuousMap.measurable_eval _).comp continuous_pitmanPath.measurable)))
  change (∫⁻ w, H w ∂wiener) = _
  rw [← (restartAt_law s).lintegral_comp hm,lintegral_prod (fun p => H (restartAt s p))
    (hm.comp (restartAt_measurable s)).aemeasurable]
  apply lintegral_congr
  intro w
  have hm' : Measurable (fun v => F (pitmanStep (pitmanPath w s) T (w s,v))) :=
    (hf.comp (measurable_pitmanStep _ _)).comp measurable_prodMk_left
  rw [pitmanNext,← lintegral_const_mul _ hm']
  apply lintegral_congr_ae
  have hw : ∀ᵐ v ∂wiener, v 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  filter_upwards [hw] with v hv
  unfold H
  rw [pitman_restart_step w v hv]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  rw [pitman_restart_before _ (hs t ht)]

/-- Conditional uniformity of the driver survives finitely many observations
of the transformed path. The factors are arbitrary nonnegative Borel tests. -/
theorem pitman_history_uniform (hs : 0 < s) (hS : ∀ t ∈ S, 0 < t ∧ t < s)
    (hg : ∀ t, Measurable (g t)) (hf : Measurable F) :
    (∫⁻ w, historyWeight S g (pitmanPath w) * F (w s,pitmanPath w s) ∂wiener) =
      ∫⁻ w, historyWeight S g (pitmanPath w) * driverMean F (pitmanPath w s) ∂wiener := by
  induction S using Finset.induction_on_max generalizing s F with
  | empty => simpa [historyWeight] using pitman_start_uniform hs hf
  | insert a S ha ih =>
    obtain ⟨ha₀,has⟩ := hS a (Finset.mem_insert_self _ _)
    have hS' (t) (ht : t ∈ S) : 0 < t ∧ t < a :=
      ⟨(hS t (Finset.mem_insert_of_mem ht)).1,ha t ht⟩
    have hna : a ∉ S := fun h => lt_irrefl _ (ha a h)
    let T := s-a
    have ht : 0 < T := tsub_pos_of_lt has
    have he : a+T = s := add_tsub_cancel_of_le has.le
    have hle : ∀ t ∈ insert a S, t ≤ a := by
      intro t h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact le_rfl
      · exact (ha t h).le
    have step {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
        (∫⁻ w, historyWeight (insert a S) g (pitmanPath w) *
          G (w s,pitmanPath w s) ∂wiener) =
        ∫⁻ w, historyWeight S g (pitmanPath w) * (g a (pitmanPath w a) *
          driverMean (pitmanNext T G) (pitmanPath w a)) ∂wiener := by
      have hm := measurable_pitmanNext T hG
      have hk : Measurable (fun p : ℝ × ℝ => g a p.2 * pitmanNext T G p) :=
        ((hg a).comp measurable_snd).mul hm
      rw [← he,pitman_restart_integral hle hg hG]
      have hu := ih ha₀ hS' hk
      simp only [driverMean_weight hm] at hu
      rw [← hu]
      apply lintegral_congr
      intro w
      simp only [historyWeight,Finset.prod_insert hna,mul_assoc,mul_left_comm]
    have hm : Measurable (fun p : ℝ × ℝ => driverMean F p.2) :=
      (measurable_driverMean hf).comp measurable_snd
    refine (step hf).trans (Eq.trans ?_ (step hm).symm)
    apply lintegral_congr_ae
    filter_upwards [pitman_nonneg a] with w hw
    rw [pitmanNext_uniform ht hf hw]

end Shocks
end
