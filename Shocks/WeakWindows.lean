import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A weak limit is unchanged under a uniformly small error in event
probabilities. The comparison measures may vary with the index. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

variable {E ι : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {P Q : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}

omit [l.IsCountablyGenerated] [l.NeBot] in
theorem weak_closed_bound (hp : Tendsto P l (𝓝 μ)) {F : Set E} (hf : IsClosed F) :
    limsup (fun i => (P i).toMeasure.real F) l ≤ μ.toMeasure.real F := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hp hf
  have hb : IsBoundedUnder (· ≤ ·) l (fun i => (P i).toMeasure.real F) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => measureReal_le_one)
  have he := ENNReal.toReal_limsup (u := fun i => (P i).toMeasure F)
    (Eventually.of_forall fun i => measure_ne_top _ _) hb
  exact he.symm.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) h)

theorem weak_transfer (hp : Tendsto P l (𝓝 μ))
    (h : ∀ F : Set E, MeasurableSet F → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, (Q i).toMeasure.real F ≤ (P i).toMeasure.real F + ε) :
    Tendsto Q l (𝓝 μ) := by
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hf
  have hu (R : ι → ProbabilityMeasure E) :
      IsBoundedUnder (· ≤ ·) l (fun i => (R i).toMeasure.real F) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => measureReal_le_one)
  apply (limsup_le_iff (isCoboundedUnder_le_of_le _ (fun i => measureReal_nonneg)) (hu Q)).mpr
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [eventually_lt_of_limsup_lt ((weak_closed_bound hp hf).trans_lt hc) (hu P),
    h F hf.measurableSet (b-c) (sub_pos.mpr hc')] with i hi he
  linarith

omit [l.NeBot] [l.IsCountablyGenerated] [HasOuterApproxClosed E] [OpensMeasurableSpace E] [MeasurableSpace E] in
theorem closed_window_inter [TopologicalSpace.MetrizableSpace E]
    {F : Set E} (hf : IsClosed F) (S : ℕ → E → E)
    (hs : ∀ f : ℕ → E, ∀ x, Tendsto (fun n => S n (f n)) atTop (𝓝 x) ↔
      Tendsto f atTop (𝓝 x)) :
    (⋂ n, S n ⁻¹' closure (S n '' F)) = F := by
  let := TopologicalSpace.metrizableSpaceMetric E
  apply Subset.antisymm
  · intro x hx
    have hx' (n : ℕ) : ∃ y ∈ F, dist (S n x) (S n y) < 1/((n:ℝ)+1) := by
      obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := Metric.mem_closure_iff.mp
        (show S n x ∈ closure (S n '' F) from mem_iInter.mp hx n)
        (1/((n:ℝ)+1)) (by positivity)
      exact ⟨y,hy,h⟩
    choose y hy hd using hx'
    have h : Tendsto (fun n => S n x) atTop (𝓝 x) := (hs (fun _ => x) x).mpr tendsto_const_nhds
    have hu : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
        show (n:ℝ) ≤ n+1 by simp) tendsto_natCast_atTop_atTop)
    exact hf.mem_of_tendsto ((hs y x).mp (h.congr_dist
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun _ => dist_nonneg) (fun n => (hd n).le)))) (Eventually.of_forall hy)
  exact fun x hx => mem_iInter.mpr fun n => subset_closure (mem_image_of_mem _ hx)

theorem weak_of_windows [BorelSpace E] [TopologicalSpace.MetrizableSpace E] (S : ℕ → E → E)
    (hc : ∀ n, Continuous (S n)) (hr : ∀ n m, n ≤ m → ∀ x, S n (S m x) = S n x)
    (hs : ∀ f : ℕ → E, ∀ x, Tendsto (fun n => S n (f n)) atTop (𝓝 x) ↔
      Tendsto f atTop (𝓝 x))
    (hw : ∀ n, Tendsto (fun i => (P i).map (S n)) l (𝓝 (μ.map (S n)))) :
    Tendsto P l (𝓝 μ) := by
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hf
  let D := fun n => S n ⁻¹' closure (S n '' F)
  have hd (n) : IsClosed (D n) := isClosed_closure.preimage (hc n)
  have hmono : Antitone D := by
    intro n m h x hx
    have he : S m x ∈ closure (S m '' F) := hx
    have hu : S m x ∈ D n := by
      apply closure_minimal _ (hd n) he
      rintro _ ⟨y,hy,rfl⟩
      change S n (S m y) ∈ closure (S n '' F)
      rw [hr n m h]
      exact subset_closure (mem_image_of_mem _ hy)
    change S n (S m x) ∈ closure (S n '' F) at hu
    rw [hr n m h] at hu
    exact hu
  have ht := tendsto_measure_iInter_atTop (μ := μ.toMeasure)
    (fun n => (hd n).measurableSet.nullMeasurableSet) hmono ⟨0,measure_ne_top _ _⟩
  rw [show (⋂ n, D n) = F from closed_window_inter hf S hs] at ht
  apply ge_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp ht)
  filter_upwards with n
  have h := weak_closed_bound (hw n) (isClosed_closure (s := S n '' F))
  have he (R : ProbabilityMeasure E) :
      (R.map (S n)).toMeasure.real (closure (S n '' F)) = R.toMeasure.real (D n) := by
    rw [Measure.real_def,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (hc n).measurable isClosed_closure.measurableSet]
    rfl
  simp only [he] at h
  refine le_trans ?_ h
  apply limsup_le_limsup
  · exact Eventually.of_forall fun i => measureReal_mono
      (fun x hx => subset_closure (mem_image_of_mem (S n) hx))
  · exact isCoboundedUnder_le_of_le _ (fun _ => measureReal_nonneg)
  · exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => measureReal_le_one)

end Shocks
end
