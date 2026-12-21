import Shocks.Envelope
import Shocks.Transfer

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {l : Filter ι}

/-- Upper tail control for any finite real-valued limit. No moment hypothesis. -/
theorem tail_small (μ : Measure ℝ) [IsFiniteMeasure μ] {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ μ {x | R ≤ |x|} < δ := by
  let S (n : ℕ) := {x : ℝ | (n : ℝ) ≤ |x|}
  have hS : Antitone S := by
    intro i j hij x hx
    change (i : ℝ) ≤ |x|
    exact le_trans (Nat.cast_le.mpr hij) (show (j : ℝ) ≤ |x| from hx)
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (isClosed_le continuous_const continuous_id.abs).measurableSet
  have hi : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact hn.not_ge (mem_iInter.mp hx n)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := S)
    (fun n => (hm n).nullMeasurableSet) hS ⟨0,measure_ne_top _ _⟩
  rw [hi,measure_empty] at ht
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (Iio_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  exact ⟨n,Nat.cast_pos.mpr hn',hn⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem weak_tail {H : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution H l Z (fun _ => P) Q) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in l, P {ω | R ≤ |H i ω|} < δ := by
  obtain ⟨R,hR,hsmall⟩ := tail_small (Q.map Z) hδ
  have hc : IsClosed {x : ℝ | R ≤ |x|} := isClosed_le continuous_const continuous_id.abs
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hc
  refine ⟨R,hR,?_⟩
  have he := eventually_lt_of_limsup_lt (hu.trans_lt hsmall)
  filter_upwards [he] with i hi
  change P.map (H i) {x | R ≤ |x|} < δ at hi
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hc.measurableSet] at hi
  exact hi

/-- A family bounded by a vanishing random error plus an arbitrarily
small multiple of a weakly convergent family vanishes in probability. -/
theorem small_slope_error {H D : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hH : TendstoInDistribution H l Z (fun _ => P) Q)
    (h : ∀ r R : ℝ, 0 < r → 0 < R → ∃ (M : ι → Ω → ℝ) (η : ℝ), 0 < η ∧
      TendstoInMeasure P M l 0 ∧
      ∀ᶠ i in l, ∀ᵐ ω ∂P, |H i ω| < R → |M i ω| < η → |D i ω| < r) :
    TendstoInMeasure P D l 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hd : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨R,hR,hb⟩ := weak_tail hH hd
  obtain ⟨M,η,hη,hm,hu⟩ := h r R hr hR
  have ht := (tendstoInMeasure_iff_dist.mp hm η hη).eventually (Iio_mem_nhds hd)
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero] at ht
  filter_upwards [hb,ht,hu] with i hi hj hk
  have hsub : {ω | r ≤ |D i ω|} ≤ᵐ[P] {ω | R ≤ |H i ω|} ∪ {ω | η ≤ |M i ω|} := by
    filter_upwards [hk] with ω hω
    intro hD
    by_cases hh : R ≤ |H i ω|
    · exact Or.inl hh
    exact Or.inr (le_of_not_gt fun ht => (not_lt_of_ge hD) (hω (lt_of_not_ge hh) ht))
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hi.le hj.le).trans_eq (ENNReal.add_halves δ)))

end Shocks
end

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

/-- A scaled root is close to the linearized prediction whenever both
the scaled intercept and the scaled envelope are controlled. -/
private theorem rescaled_zero_bound {J : ℝ → ℝ} {d ε M b c r R : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (he : 0 < ε) (he' : ε ≤ d/2)
    (hε : ε*R ≤ d^2*r/4)
    (hM : ∀ x, |J x - J 0 - d*x| - ε*|x| ≤ M) (hb : J b = 0)
    (hH : |c*J 0| < R) (hm : |c*M| < d*r/4) :
    |c*b - (-(c*J 0)/d)| < r := by
  let e := c*b - (-(c*J 0)/d)
  have hscale : d*|e| = c*|J 0 + d*b| := by
    have hi : d*e = c*(J 0 + d*b) := by
      dsimp [e]
      field_simp
      ring
    simpa only [abs_mul,abs_of_pos hd,abs_of_nonneg hc] using congrArg abs hi
  have hle : (d-ε)*(d*|e|) ≤ d*(c*M) + ε*|c*J 0| := by
    rw [hscale,abs_mul,abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_left (zero_error hd he.le hM hb) hc]
  have hh : (d/2)*(d*|e|) < (d/2)*(d*r) := by
    have h₁ := mul_le_mul_of_nonneg_right (show d/2 ≤ d-ε by linarith)
      (mul_nonneg hd.le (abs_nonneg e))
    have h₂ := mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hm) hd
    have h₃ := mul_lt_mul_of_pos_left hH he
    linarith only [h₁,hle,h₂,h₃,hε]
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hh (by positivity)) hd.le

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : Filter ι} {c : ι → ℝ} {d : ℝ} {J : ι → Ω → ℝ → ℝ} {Z : Ω' → ℝ}

/-- The vertical intercept predicts every zero up to an error vanishing in
probability. The scale may be any eventually nonnegative deterministic function. -/
theorem root_approx (hd : 0 < d) (hc : ∀ᶠ i in l, 0 ≤ c i)
    (hH : TendstoInDistribution (fun i ω => c i * J i ω 0) l Z (fun _ => P) Q)
    (hM : ∀ ε : ℝ, 0 < ε → ε < d → ∃ M : ι → Ω → ℝ,
      TendstoInMeasure P (fun i ω => c i * M i ω) l 0 ∧
      ∀ i, ∀ᵐ ω ∂P, ∀ x, |J i ω x - J i ω 0 - d*x| - ε*|x| ≤ M i ω)
    (b : ι → Ω → ℝ) (hb : ∀ i, ∀ᵐ ω ∂P, J i ω (b i ω) = 0) :
    TendstoInMeasure P (fun i ω => c i*b i ω - (-(c i*J i ω 0)/d)) l 0 := by
  apply small_slope_error hH
  intro r R hr hR
  let ε := min (d/2) (d^2*r/4/R)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ d/2 := min_le_left _ _
  have hε : ε*R ≤ d^2*r/4 := (le_div_iff₀ hR).mp (min_le_right _ _)
  obtain ⟨M,hm,hu⟩ := hM ε he (by linarith)
  refine ⟨_,d*r/4,by positivity,hm,?_⟩
  filter_upwards [hc] with i hi
  filter_upwards [hb i,hu i] with ω hw hm'
  exact rescaled_zero_bound hd hi he he' hε hm' hw

end Shocks
end

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : Filter ι} {c : ι → ℝ} {d : ℝ} {J : ι → Ω → ℝ → ℝ} {Z : Ω' → ℝ}

omit [IsProbabilityMeasure P] in
theorem sub_vanishes {A B : ι → Ω → ℝ} (ha : TendstoInMeasure P A l 0)
    (hb : TendstoInMeasure P B l 0) : TendstoInMeasure P (A-B) l 0 := by
  rw [tendstoInMeasure_iff_dist] at *
  intro r hr
  have ht := (ha (r/2) (by positivity)).add (hb (r/2) (by positivity))
  simp only [zero_add, Pi.zero_apply, Real.dist_eq, sub_zero, Pi.sub_apply] at ht ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun i => ?_)
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  change r ≤ |A i ω - B i ω| at hω
  change r/2 ≤ |A i ω| ∨ r/2 ≤ |B i ω|
  by_contra! hh
  linarith [(abs_sub (A i ω) (B i ω)),hh.1,hh.2]

/-- Lemma 5.1 for any eventually nonnegative scale c. The actual zero interval
is used on every good sample. Path properties are required almost surely
for each index separately, with no simultaneous event over time. -/
theorem lemma_5_1 [l.IsCountablyGenerated] (hd : 0 < d) (hc : ∀ᶠ i in l, 0 ≤ c i)
    (hm : ∀ i x, AEMeasurable (fun ω => J i ω x) P)
    (hp : ∀ i, ∀ᵐ ω ∂P, Continuous (J i ω) ∧ Monotone (J i ω) ∧ Slopes (J i ω) d)
    (hH : TendstoInDistribution (fun i ω => c i * J i ω 0) l Z (fun _ => P) Q)
    (hM : ∀ ε : ℝ, 0 < ε → ε < d →
      TendstoInMeasure P (fun i ω => c i * envelope d ε (J i ω)) l 0) :
    TendstoInMeasure P (fun i ω => c i *
      (rightShock (fun _ => 0) (J i ω) - leftShock (fun _ => 0) (J i ω))) l 0 ∧
    TendstoInDistribution (fun i ω => c i * rightShock (fun _ => 0) (J i ω))
      l (fun ω => -(Z ω)/d) (fun _ => P) Q ∧
    TendstoInDistribution (fun i ω => c i * leftShock (fun _ => 0) (J i ω))
      l (fun ω => -(Z ω)/d) (fun _ => P) Q := by
  let A := fun i ω => leftShock (fun _ => 0) (J i ω)
  let B := fun i ω => rightShock (fun _ => 0) (J i ω)
  let H := fun i ω => -(c i * J i ω 0)/d
  have hX (i : ι) : ∀ᵐ ω ∂P, Crossing (fun _ => 0) (J i ω) := by
    filter_upwards [hp i] with ω h
    exact crossing_zero hd h.1 h.2.1 h.2.2
  have hbound : ∀ ε : ℝ, 0 < ε → ε < d → ∃ M : ι → Ω → ℝ,
      TendstoInMeasure P (fun i ω => c i * M i ω) l 0 ∧
      ∀ i, ∀ᵐ ω ∂P, ∀ x, |J i ω x - J i ω 0 - d*x| - ε*|x| ≤ M i ω := by
    intro ε he hed
    refine ⟨fun i ω => envelope d ε (J i ω),hM ε he hed,fun i => ?_⟩
    filter_upwards [hp i] with ω h
    exact le_envelope h.1 h.2.2 he
  have ha := root_approx hd hc hH hbound A (fun i => (hX i).mono fun ω h =>
    Eq.symm (show 0 = J i ω (A i ω) from h.left.1))
  have hb := root_approx hd hc hH hbound B (fun i => (hX i).mono fun ω h =>
    Eq.symm (show 0 = J i ω (B i ω) from h.right.1))
  have ht : TendstoInDistribution H l (fun ω => -(Z ω)/d) (fun _ => P) Q :=
    hH.continuous_comp (g := fun x : ℝ => -x/d) (by fun_prop)
  refine ⟨?_,tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht hb ?_,
    tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht ha ?_⟩
  · have hw := sub_vanishes hb ha
    refine hw.congr_left (fun i => Eventually.of_forall fun ω => ?_)
    change c i*B i ω - H i ω - (c i*A i ω - H i ω) = c i*(B i ω - A i ω)
    ring
  · intro i
    exact aemeasurable_const.mul (endpoints_aemeasurable (hm i) (hX i)).2
  · intro i
    exact aemeasurable_const.mul (endpoints_aemeasurable (hm i) (hX i)).1

end Shocks
end

open Filter Set Topology MeasureTheory StationaryHorizon

noncomputable section
namespace Shocks

def difference (L : Field) (p q : CFP) (t x : ℝ) :=
  flow L 0 t (path q) x - flow L 0 t (path p) x

def lowerFront (L : Field) (p q : CFP) (t : ℝ) :=
  leftInterface L 0 t (leftShock (path p) (path q)) (fun x => max (path p x) (path q x))

def upperFront (L : Field) (p q : CFP) (t : ℝ) :=
  rightInterface L 0 t (rightShock (path p) (path q)) (fun x => max (path p x) (path q x))

theorem difference_properties {L : Field} {C θ t : ℝ} {p q : CFP}
    (hL : GlobalParabolicBound L C) (hl : SliceContinuous L 0) (hq : Quadrangle L)
    (ht : 0 < t) (hθ : 0 < θ) (hx : (p,q) ∈ X θ) :
    let J := difference L p q t
    (Continuous J ∧ Monotone J ∧ Slopes J (4*θ)) ∧
    leftShock (fun _ => 0) J = lowerFront L p q t ∧
    rightShock (fun _ => 0) J = upperFront L p q t := by
  have he := preserve_X hL hl hq ht hx
  obtain ⟨h₁,h₂⟩ := proposition_2_3 hL hl hq ht hθ hx
  have hz : zeros (fun _ => 0) (difference L p q t) =
      zeros (flow L 0 t (path p)) (flow L 0 t (path q)) := by
    ext x
    change 0 = flow L 0 t (path q) x - flow L 0 t (path p) x ↔
      flow L 0 t (path p) x = flow L 0 t (path q) x
    rw [eq_comm,sub_eq_zero,eq_comm]
  refine ⟨⟨(flow_regular hL hl ht q).1.sub (flow_regular hL hl ht p).1,
    he.2,?_⟩,(congrArg sInf hz).trans h₁,(congrArg sSup hz).trans h₂⟩
  intro l hm
  have hs := (he.1.2 l hm).sub (he.1.1 l hm)
  rw [show 2*θ - -(2*θ) = 4*θ by ring] at hs
  simp only [← sub_div] at hs
  exact hs

/-- Combine Proposition 2.3 and Lemma 5.1. This is the transfer from a height
limit to the actual competition interfaces for all three fluctuation scales. -/
theorem interface_limit {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : Filter ι} [l.IsCountablyGenerated] {θ : ℝ} {c T : ι → ℝ} {Z : Ω' → ℝ}
    {L : Ω → Field} {p q : Ω → CFP} (hθ : 0 < θ) (ht : ∀ i, 0 < T i)
    (hc : ∀ᶠ i in l, 0 ≤ c i)
    (hreg : ∀ᵐ ω ∂P, (∃ C, GlobalParabolicBound (L ω) C) ∧
      SliceContinuous (L ω) 0 ∧ Quadrangle (L ω) ∧ (p ω,q ω) ∈ X θ)
    (hm : ∀ i x, AEMeasurable (fun ω => difference (L ω) (p ω) (q ω) (T i) x) P)
    (hH : TendstoInDistribution
      (fun i ω => c i * difference (L ω) (p ω) (q ω) (T i) 0) l Z (fun _ => P) Q)
    (hM : ∀ ε : ℝ, 0 < ε → ε < 4*θ → TendstoInMeasure P
      (fun i ω => c i * envelope (4*θ) ε (difference (L ω) (p ω) (q ω) (T i))) l 0) :
    TendstoInMeasure P (fun i ω => c i *
      (upperFront (L ω) (p ω) (q ω) (T i) - lowerFront (L ω) (p ω) (q ω) (T i))) l 0 ∧
    TendstoInDistribution (fun i ω => c i * upperFront (L ω) (p ω) (q ω) (T i))
      l (fun ω => -(Z ω)/(4*θ)) (fun _ => P) Q ∧
    TendstoInDistribution (fun i ω => c i * lowerFront (L ω) (p ω) (q ω) (T i))
      l (fun ω => -(Z ω)/(4*θ)) (fun _ => P) Q := by
  let J := fun i ω => difference (L ω) (p ω) (q ω) (T i)
  have he (i : ι) : ∀ᵐ ω ∂P,
      (Continuous (J i ω) ∧ Monotone (J i ω) ∧ Slopes (J i ω) (4*θ)) ∧
      leftShock (fun _ => 0) (J i ω) = lowerFront (L ω) (p ω) (q ω) (T i) ∧
      rightShock (fun _ => 0) (J i ω) = upperFront (L ω) (p ω) (q ω) (T i) := by
    filter_upwards [hreg] with ω hω
    obtain ⟨⟨_,hb⟩,hl,hq,hx⟩ := hω
    exact difference_properties hb hl hq (ht i) hθ hx
  obtain ⟨hw,hr,hl⟩ := lemma_5_1 (J := J) (d := 4*θ) (by positivity) hc hm
    (fun i => (he i).mono fun _ h => h.1) hH hM
  refine ⟨hw.congr_left ?_,hr.congr ?_ .rfl,hl.congr ?_ .rfl⟩
  · intro i
    filter_upwards [he i] with ω h
    exact congrArg (fun x => c i * x) (congrArg₂ (· - ·) h.2.2 h.2.1)
  · intro i
    filter_upwards [he i] with ω h
    exact congrArg (fun x => c i * x) h.2.2
  · intro i
    filter_upwards [he i] with ω h
    exact congrArg (fun x => c i * x) h.2.1

end Shocks
end
