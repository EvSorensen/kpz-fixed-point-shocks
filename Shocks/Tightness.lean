import Shocks.Split
import Shocks.HeightCLT

/-! Tightness at deterministic times and the limiting increment argument for Proposition 4.8. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ}

def TightAtInfinity (P : Measure Ω) (X : ℕ → Ω → ℝ) :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ R : ℝ, 0 < R ∧
    ∀ᶠ n in atTop, P {ω | R < |X n ω|} ≤ δ

theorem tight_scaled (h : TightAtInfinity P X) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => c n * X n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨R,_,hR⟩ := h δ hδ
  have hs := hc.abs.mul_const R
  rw [abs_zero,zero_mul] at hs
  filter_upwards [hR,hs.eventually (Iio_mem_nhds hr)] with n hn hsmall
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  change r ≤ |c n * X n ω| at hω
  rw [abs_mul] at hω
  change R < |X n ω|
  by_contra! hle
  exact (not_lt_of_ge hω) ((mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_lt hsmall)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The same tail bound works at every lag. Only convergence for each fixed
lag is needed, so the two limits need never be interchanged. -/
theorem tight_increment_limits (h : TightAtInfinity P X)
    (hi : ∀ k : ℕ, TendstoInDistribution (fun n ω => X (n+(k+1)) ω - X n ω)
      atTop (Y k) (fun _ => P) Q) :
    TightAtInfinity Q Y := by
  intro δ hδ
  obtain ⟨R,hR,hb⟩ := h (δ/2) (ENNReal.half_pos hδ.ne')
  refine ⟨R+R,by positivity,.of_forall fun k => ?_⟩
  have ho : IsOpen {x : ℝ | R+R < |x|} := isOpen_lt continuous_const continuous_id.abs
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hi k).tendsto ho
  rw [← show (Q.map (Y k)) {x : ℝ | R+R < |x|} = Q {ω | R+R < |Y k ω|} from
    Measure.map_apply_of_aemeasurable (hi k).aemeasurable_limit ho.measurableSet]
  refine hp.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  have ht : Tendsto (fun n : ℕ => n+(k+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (k+1)) tendsto_id
  filter_upwards [hb,ht.eventually hb] with n hn hn'
  change P.map (fun ω => X (n+(k+1)) ω - X n ω) {x : ℝ | R+R < |x|} ≤ δ
  rw [Measure.map_apply_of_aemeasurable ((hi k).forall_aemeasurable n) ho.measurableSet]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hn' hn).trans_eq (ENNReal.add_halves δ)))
  intro ω hω
  change R+R < |X (n+(k+1)) ω - X n ω| at hω
  change R < |X (n+(k+1)) ω| ∨ R < |X n ω|
  by_contra! hle
  exact hω.not_ge ((abs_sub _ _).trans (add_le_add hle.1 hle.2))

theorem gaussian_not_tight {v : ℝ≥0} (hv : v ≠ 0) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hd : TendstoInDistribution (fun n ω => c n * X n ω) atTop id
      (fun _ => P) (gaussianReal 0 v)) :
    ¬ TightAtInfinity P X := by
  intro h
  have hz := (tight_scaled h hc).tendstoInDistribution hd.forall_aemeasurable
  have he := tendstoInDistribution_unique _ hd hz
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  rw [Measure.map_id] at he
  change gaussianReal 0 v = P.map (fun _ => (0:ℝ)) at he
  rw [Measure.map_const,measure_univ,one_smul] at he
  have hh : (gaussianReal 0 v) {0} = 0 := measure_singleton _
  rw [he] at hh
  simp at hh

end Shocks
end

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem sign_tail {U : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (U n))
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, U n ω < 0) :
    Tendsto (fun n => P {ω | 0 ≤ U n ω}) atTop (𝓝 0) := by
  let B (n : ℕ) := ⋃ k ≥ n, {ω | 0 ≤ U k ω}
  have hb (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const (hm k)
  have hB : Antitone B := by
    intro i j hij ω hω
    obtain ⟨k,hk⟩ := mem_iUnion.mp hω
    obtain ⟨hjk,hk⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hij.trans hjk,hk⟩⟩
  have hzero : P (⋂ n, B n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with ω hω
    obtain ⟨m,hm'⟩ := eventually_atTop.mp hω
    intro he
    obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp he m)
    obtain ⟨hmk,hk⟩ := mem_iUnion.mp hk
    exact (hm' k hmk).not_ge hk
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := B)
    (fun n => (hb n).nullMeasurableSet) hB ⟨0,measure_ne_top _ _⟩
  rw [hzero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => measure_mono fun ω hω =>
      mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hω⟩⟩)

theorem closed_tail_eventually {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {δ : ℝ≥0∞}
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q)
    (hz : Q {ω | 0 ≤ Z ω} < δ) :
    ∀ᶠ n in atTop, P {ω | 0 ≤ X n ω} < δ := by
  have hc : IsClosed (Ici (0:ℝ)) := isClosed_Ici
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hc
  have hh : Q.map Z (Ici 0) < δ := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hc.measurableSet]
    exact hz
  filter_upwards [eventually_lt_of_limsup_lt (hu.trans_lt hh)] with n hn
  change P.map (X n) (Ici 0) < δ at hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hc.measurableSet] at hn
  exact hn

/-- One half of the tightness argument in (4.11), at deterministic times.
Once the dominant centered branch is negative at a test point, a positive
centered maximum there forces the other branch to exceed the height gap. -/
theorem one_sided_gap_tail {D : ℕ → Ω → ℝ}
    {A B M : ℕ → ℕ → Ω → ℝ} {U W : ℕ → Ω' → ℝ}
    (hmax : ∀ n k, ∀ᵐ ω ∂P,
      M n k ω = max (A n k ω) (D n ω + B n k ω) - max 0 (D n ω))
    (hm : Tendsto (fun k => P {ω | M 0 k ω ≤ 0}) atTop (𝓝 0))
    (hs : ∀ n k, P {ω | M n k ω ≤ 0} = P {ω | M 0 k ω ≤ 0})
    (hw : Tendsto (fun k => Q {ω | 0 ≤ W k ω}) atTop (𝓝 0))
    (ha : ∀ k, TendstoInDistribution (fun n => A n k) atTop (U k) (fun _ => P) Q)
    (hb : ∀ k, TendstoInDistribution (fun n => B n k) atTop (W k) (fun _ => P) Q)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, P {ω | R < D n ω} ≤ δ := by
  have h₂ := ENNReal.half_pos hδ.ne'
  have h₄ := ENNReal.half_pos h₂.ne'
  obtain ⟨k,hk,hk'⟩ := ((hm.eventually (Iio_mem_nhds h₄)).and
    (hw.eventually (Iio_mem_nhds h₄))).exists
  obtain ⟨R,hR,hR'⟩ := weak_tail (ha k) h₂
  refine ⟨R,hR,?_⟩
  filter_upwards [hR',closed_tail_eventually (hb k) hk'] with n hn hn'
  have hm' : P {ω | M n k ω ≤ 0} < δ/2/2 := by rw [hs n k]; exact hk
  have hu := (measure_union_le _ _).trans (add_le_add hm'.le hn'.le)
  rw [ENNReal.add_halves] at hu
  have hv := (measure_union_le _ _).trans (add_le_add hu hn.le)
  rw [ENNReal.add_halves] at hv
  refine le_trans (measure_mono_ae ?_) hv
  filter_upwards [hmax n k] with ω he
  change R < D n ω → (M n k ω ≤ 0 ∨ 0 ≤ B n k ω) ∨ R ≤ |A n k ω|
  intro hd
  by_contra! hh
  have hA := (abs_lt.mp hh.2).2
  have hB := hh.1.2
  have hle : max (A n k ω) (D n ω + B n k ω) ≤ max 0 (D n ω) :=
    (max_le (hA.trans hd).le (by linarith)).trans (le_max_right _ _)
  exact hh.1.1.not_ge (he.trans_le (sub_nonpos.mpr hle))

end Shocks
end

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

theorem slope_sign {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun x => f x / x) atTop (𝓝 d)) :
    ∀ᶠ n : ℕ in atTop, 0 < f n := by
  filter_upwards [(h.comp tendsto_natCast_atTop_atTop).eventually (Ioi_mem_nhds hd),
    eventually_gt_atTop 0] with n hn hn'
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  change 0 < f n / (n:ℝ) at hn
  exact (div_pos_iff_of_pos_right hpos).mp hn

theorem sign_right {f : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ) (h : Slopes f (-(2*θ))) :
    ∀ᶠ n : ℕ in atTop, f n < 0 := by
  have hh := (h atTop (by simp)).neg
  simp only [neg_neg,← neg_div] at hh
  simpa only [neg_pos] using slope_sign (f := fun x => -f x) (by positivity : 0 < 2*θ) hh

theorem sign_left {f : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ) (h : Slopes f (2*θ)) :
    ∀ᶠ n : ℕ in atTop, f (-(n:ℝ)) < 0 := by
  have hh := (h atBot (by simp)).comp tendsto_neg_atTop_atBot
  have ht : Tendsto (fun x => -f (-x) / x) atTop (𝓝 (2*θ)) := by
    change Tendsto (fun x => f (-x) / -x) atTop _ at hh
    simpa only [div_neg,neg_div] using hh
  simpa only [neg_pos] using slope_sign (f := fun x => -f (-x)) (by positivity : 0 < 2*θ) ht

theorem sign_V {p : CFP} {θ : ℝ} (hθ : 0 < θ) (hp : p ∈ V θ) :
    ∀ᶠ n : ℕ in atTop, 0 < path p n ∧ 0 < path p (-(n:ℝ)) := by
  have hr : Tendsto (fun x => path p x / x) atTop (𝓝 (2*θ)) := by
    apply (hp atTop (by simp)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [abs_of_pos hx]
  have hl : Tendsto (fun x => path p (-x) / x) atTop (𝓝 (2*θ)) := by
    apply ((hp atBot (by simp)).comp tendsto_neg_atTop_atBot).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,abs_neg,abs_of_pos hx]
  exact (slope_sign (by positivity) hr).and (slope_sign (f := fun x => path p (-x))
    (by positivity) hl)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The height gap at deterministic integer times is tight. The only
attraction input here is one-point convergence for the two centered branches. -/
theorem tight_gap_of_invariant_max {θ : ℝ} (hθ : 0 < θ)
    {D : ℕ → Ω → ℝ} {A B : ℕ → Ω → ℝ → ℝ} {M : ℕ → Ω → CFP}
    {U W : Ω' → C(ℝ,ℝ)}
    (hmax : ∀ n, ∀ᵐ ω ∂P, ∀ x, path (M n ω) x =
      max (A n ω x) (D n ω + B n ω x) - max 0 (D n ω))
    (hm : Measurable (M 0)) (hs : ∀ n, IdentDistrib (M n) (M 0) P P)
    (hv : ∀ᵐ ω ∂P, M 0 ω ∈ V θ)
    (hu : Measurable U) (hw : Measurable W)
    (hsu : ∀ᵐ ω ∂Q, Slopes (U ω) (-(2*θ))) (hsw : ∀ᵐ ω ∂Q, Slopes (W ω) (2*θ))
    (ha : ∀ x, TendstoInDistribution (fun n ω => A n ω x) atTop (fun ω => U ω x)
      (fun _ => P) Q)
    (hb : ∀ x, TendstoInDistribution (fun n ω => B n ω x) atTop (fun ω => W ω x)
      (fun _ => P) Q) : TightAtInfinity P D := by
  have he (n : ℕ) (x : ℝ) : P {ω | path (M n ω) x ≤ 0} = P {ω | path (M 0 ω) x ≤ 0} := by
    simpa only [preimage,mem_Iic,Function.comp_apply] using
      ((hs n).comp ((continuous_eval_const x).comp continuous_path).measurable).measure_mem_eq
        (measurableSet_Iic (a := (0 : ℝ)))
  have ht (z : ℕ → ℝ) (hz : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, 0 < path (M 0 ω) (z k)) :
      Tendsto (fun k => P {ω | path (M 0 ω) (z k) ≤ 0}) atTop (𝓝 0) := by
    have h₁ := sign_tail (P := P) (U := fun k ω => -path (M 0 ω) (z k))
      (fun k => (((continuous_eval_const _).comp continuous_path).measurable.comp hm).neg)
      (by simpa only [neg_neg_iff_pos] using hz)
    simpa only [neg_nonneg] using h₁
  have hneg : ∀ n, ∀ᵐ ω ∂P, ∀ x, path (M n ω) x =
      max (B n ω x) (-D n ω + A n ω x) - max 0 (-D n ω) := by
    intro n
    filter_upwards [hmax n] with ω hω x
    rw [hω x]
    grind
  intro δ hδ
  have hd := ENNReal.half_pos hδ.ne'
  obtain ⟨R,hR,hr⟩ := one_sided_gap_tail (D := D)
    (A := fun n k ω => A n ω (-(k:ℝ))) (B := fun n k ω => B n ω (-(k:ℝ)))
    (M := fun n k ω => path (M n ω) (-(k:ℝ)))
    (U := fun k ω => U ω (-(k:ℝ))) (W := fun k ω => W ω (-(k:ℝ)))
    (fun n k => (hmax n).mono fun ω h => h _)
    (ht _ (hv.mono fun ω h => (sign_V hθ h).mono fun _ h => h.2))
    (fun n k => he n _) (sign_tail (fun _ => (ContinuousMap.measurable_eval _).comp hw)
      (hsw.mono fun _ h => sign_left hθ h)) (fun k => ha _) (fun k => hb _) hd
  obtain ⟨S,hS,hs'⟩ := one_sided_gap_tail (D := fun n ω => -D n ω)
    (A := fun n k ω => B n ω k) (B := fun n k ω => A n ω k)
    (M := fun n k ω => path (M n ω) k)
    (U := fun k ω => W ω k) (W := fun k ω => U ω k)
    (fun n k => (hneg n).mono fun ω h => h _)
    (ht _ (hv.mono fun ω h => (sign_V hθ h).mono fun _ h => h.1))
    (fun n k => he n _) (sign_tail (fun _ => (ContinuousMap.measurable_eval _).comp hu)
      (hsu.mono fun _ h => sign_right hθ h)) (fun k => hb _) (fun k => ha _) hd
  refine ⟨max R S,lt_max_of_lt_left hR,?_⟩
  filter_upwards [hr,hs'] with n hn hn'
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (ENNReal.add_halves δ)))
  intro ω hω
  change max R S < |D n ω| at hω
  change R < D n ω ∨ S < -D n ω
  rw [lt_abs] at hω
  rcases hω with h|h
  · exact Or.inl ((le_max_left _ _).trans_lt h)
  · exact Or.inr (by linarith [le_max_right R S])

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

/-- Last contradiction in Proposition 4.8. Any tight gap whose late
increments converge in law to the stationary two-direction increments
would force a nondegenerate Gaussian to have the law of zero. -/
theorem no_tight_gap {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (h : TightAtInfinity P D)
    (hi : ∀ k : ℕ, TendstoInDistribution (fun n ω => D (n+(k+1)) ω - D n ω)
      atTop (Y k) (fun _ => P) Q)
    (hY : TendstoInDistribution (fun (k : ℕ) ω => (Real.sqrt ((k:ℝ)+1))⁻¹ * Y k ω)
      atTop id (fun _ => Q) (gaussianReal 0 v)) : False := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact gaussian_not_tight hv (Real.tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop
    hY (tight_increment_limits h hi)

end Shocks
end
