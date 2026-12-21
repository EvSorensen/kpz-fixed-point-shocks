import Shocks.Tightness

/-! Control of maximizers and transfer from agreement on compact windows. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A property holds up to an arbitrarily small probability of failure if a
sufficiently large deterministic bound is allowed, uniformly for late times. -/
def Controlled (P : Measure Ω) (E : ℝ → ℕ → Ω → Prop) :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, P {ω | ¬ E R n ω} ≤ δ

variable {E F : ℝ → ℕ → Ω → Prop}

theorem Controlled.mono (h : Controlled P E)
    (he : ∀ R : ℝ, 0 < R → ∃ S : ℝ, 0 < S ∧ ∀ n, ∀ᵐ ω ∂P, E R n ω → F S n ω) :
    Controlled P F := by
  intro δ hδ
  obtain ⟨R,hR,hb⟩ := h δ hδ
  obtain ⟨S,hS,ht⟩ := he R hR
  refine ⟨S,hS,?_⟩
  filter_upwards [hb] with n hn
  refine (measure_mono_ae ?_).trans hn
  filter_upwards [ht n] with ω hω
  exact mt hω

theorem Controlled.combine {H : ℝ → ℕ → Ω → Prop} (h : Controlled P E)
    (h' : Controlled P F) (he : ∀ R S : ℝ, 0 < R → 0 < S →
      ∃ T : ℝ, 0 < T ∧ ∀ n, ∀ᵐ ω ∂P, E R n ω → F S n ω → H T n ω) :
    Controlled P H := by
  intro δ hδ
  have hd := ENNReal.half_pos hδ.ne'
  obtain ⟨R,hR,hb⟩ := h _ hd
  obtain ⟨S,hS,hb'⟩ := h' _ hd
  obtain ⟨T,hT,ht⟩ := he R S hR hS
  refine ⟨T,hT,?_⟩
  filter_upwards [hb,hb'] with n hn hn'
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (ENNReal.add_halves δ)))
  filter_upwards [ht n] with ω hω
  change (¬ H T n ω) → (¬ E R n ω) ∨ ¬ F S n ω
  exact fun hh => or_iff_not_imp_left.mpr fun h₁ h₂ => hh (hω (not_not.mp h₁) h₂)

theorem controlled_gap {D : ℕ → Ω → ℝ} (hd : TightAtInfinity P D) :
    Controlled P (fun R n ω => |D n ω| ≤ R) := by
  simpa only [Controlled,TightAtInfinity,not_le] using hd

variable [IsProbabilityMeasure P]

theorem controlled_stationary {α : Type*} [MeasurableSpace α] {X : ℕ → Ω → α}
    {Y : Ω → α} (hx : ∀ n, IdentDistrib (X n) Y P P) {B : ℝ → Set α}
    (hm : ∀ r, MeasurableSet (B r)) (hb : Monotone B)
    (hf : ∀ᵐ ω ∂P, ∃ r, Y ω ∈ B r) :
    Controlled P (fun R n ω => X n ω ∈ B R) := by
  let S (k : ℕ) := Y ⁻¹' (B k)ᶜ
  have hS : Antitone S := fun i j hij ω hω hi => hω (hb (Nat.cast_le.mpr hij) hi)
  have he : P (⋂ k, S k) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hf] with ω hω
    obtain ⟨R,hR⟩ := hω
    obtain ⟨k,hk⟩ := exists_nat_gt R
    intro hall
    exact mem_iInter.mp hall k (hb hk.le hR)
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := S)
    (fun k => (hx 0).aemeasurable_snd.nullMeasurableSet_preimage (hm k).compl)
    hS ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  intro δ hδ
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually (Iio_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  refine ⟨k,Nat.cast_pos.mpr hk',.of_forall fun n => ?_⟩
  exact ((hx n).measure_mem_eq (hm k).compl).le.trans (show P (S k) < δ from hk).le

theorem controlled_caps {X : ℕ → Ω → C(ℝ,ℝ)} {Y : Ω → C(ℝ,ℝ)}
    (hx : ∀ n, IdentDistrib (X n) Y P P)
    (ha : ∀ᵐ ω ∂P, Admissible (Y ω)) {a : ℝ} (hp : 0 < a) :
    Controlled P (fun R n ω => ∀ x, X n ω x - a*x^2 ≤ R) := by
  let B (R : ℝ) := {p : C(ℝ,ℝ) | ∀ x, p x - a*x^2 ≤ R}
  refine controlled_stationary (B := B) hx (fun r => ?_)
    (fun i j hij p h x => (h x).trans hij) (ha.mono fun _ h => h a hp)
  simp only [B,ofPred_forall]
  apply IsClosed.measurableSet
  exact isClosed_iInter fun x =>
    isClosed_le ((continuous_eval_const x).sub continuous_const) continuous_const

theorem tendsto_of_match {X Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hx : ∀ n, AEMeasurable (X n) P) (hy : ∀ n, IdentDistrib (Y n) Z P P)
    (he : Tendsto (fun n => P {ω | X n ω = Y n ω}) atTop (𝓝 1)) :
    TendstoInDistribution X atTop Z (fun _ => P) P := by
  have hd : TendstoInDistribution Y atTop Z (fun _ => P) P :=
    tendstoInDistribution_of_identDistrib 0
      (fun i => (hy 0).trans (hy i).symm) (hy 0)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hd ?_ hx
  have ht := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) he (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at ht
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => ?_)
  rw [← prob_compl_eq_one_sub₀ (nullMeasurableSet_eq_fun (hx n) (hy n).aemeasurable_fst)]
  apply measure_mono
  intro ω hω heq
  change X n ω = Y n ω at heq
  change r ≤ dist (X n ω - Y n ω) 0 at hω
  simp only [heq,sub_self,dist_self,not_le.mpr hr] at hω

end Shocks
end

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The local matching event can be used even if it is only given in outer
probability. The exceptional event in the cutoff estimate need not be measurable. -/
theorem probability_match {E : ℝ → ℕ → Ω → Prop} (hc : Controlled P E)
    {H : ℝ → ℕ → Set Ω} (hh : ∀ R : ℝ, 0 < R →
      Tendsto (fun n => P (H R n)) atTop (𝓝 1)) {B : ℕ → Set Ω}
    (he : ∀ R, 0 < R → ∀ n, ∀ᵐ ω ∂P, E R n ω → ω ∈ H R n → ω ∈ B n) :
    Tendsto (fun n => P (B n)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n => 1 - P (B n)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro δ hδ
    have hd := ENNReal.half_pos hδ.ne'
    obtain ⟨R,hR,hr⟩ := hc _ hd
    have hs := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) (hh R hR)
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at hs
    filter_upwards [hr,hs.eventually (Iio_mem_nhds hd)] with n hn hn'
    have hu : P (H R n) ≤ P {ω | ¬ E R n ω} + P (B n) := by
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [he R hR n] with ω hω
      exact fun hx => or_iff_not_imp_left.mpr fun h => hω (not_not.mp h) hx
    have ha := tsub_le_iff_right.mp (show 1 - P (H R n) < δ/2 from hn').le
    apply tsub_le_iff_right.mpr
    apply ha.trans
    exact (add_le_add le_rfl (hu.trans (add_le_add hn le_rfl))).trans_eq
      (by rw [← add_assoc, ENNReal.add_halves])
  have ht := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hzero
    (Or.inl ENNReal.one_ne_top)
  simpa only [tsub_zero,ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] using ht

def nearMax (f T : ℝ → ℝ) (x : ℝ) := ∀ y, f y + T y ≤ f x + T x

theorem max_confined {a R : ℝ} (ha : 0 < a) (hr : 0 < R)
    {f T : ℝ → ℝ} (hf : ∀ x, f x - f 0 - a*x^2 ≤ R)
    (ht : ∀ x, T x - T 0 + (2*a)*x^2 ≤ R) {z : ℝ} (hz : nearMax f T z) :
    |z| ≤ 1+2*R/a := by
  by_contra! h
  have h₁ : 1 < |z| := by linarith [show 0 < 2*R/a by positivity]
  have h₂ : |z| ≤ z^2 := by nlinarith [sq_abs z]
  have h₃ := (div_lt_iff₀ ha).mp (show 2*R/a < z^2 by linarith)
  linarith [hf z,ht z,hz 0]

theorem same_value {f g T : ℝ → ℝ} {a R x y : ℝ} (ha : 0 < a) (hr : 0 < R)
    (hf : ∀ z, f z - f 0 - a*z^2 ≤ R) (hg : ∀ z, g z - g 0 - a*z^2 ≤ R)
    (ht : ∀ z, T z - T 0 + (2*a)*z^2 ≤ R)
    (he : ∀ z ∈ Icc (-(1+2*R/a)) (1+2*R/a), f z = g z)
    (hx : nearMax f T x) (hy : nearMax g T y) :
    f x + T x = g y + T y := by
  have h₁ := he x (abs_le.mp (max_confined ha hr hf ht hx))
  have h₂ := he y (abs_le.mp (max_confined ha hr hg ht hy))
  linarith [hx y,hy x]

end Shocks
end
