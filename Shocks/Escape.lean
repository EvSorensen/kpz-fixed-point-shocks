import Shocks.Tightness

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- In a stationary sequence an event that can occur only finitely often
almost surely must have probability zero. No temporal independence is needed. -/
theorem stationary_escape {A : ℕ → Set Ω} (ha : ∀ n, MeasurableSet (A n))
    (hs : ∀ n, P (A n) = P (A 0)) (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n) :
    P (A 0) = 0 := by
  classical
  let U (n : ℕ) (ω : Ω) : ℝ := if ω ∈ A n then 0 else -1
  have hm (n : ℕ) : Measurable (U n) := Measurable.ite (ha n) measurable_const measurable_const
  have ht := sign_tail (P := P) hm (he.mono fun ω hw =>
    hw.mono fun n hn => by simp [U,hn])
  have hc : Tendsto (fun n => P {ω | 0 ≤ U n ω}) atTop (𝓝 (P (A 0))) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [← hs n]
    congr 1
    ext ω
    by_cases h : ω ∈ A n <;> simp [U,h]
  exact tendsto_nhds_unique hc ht

/-- The stationarity argument of Lemma 4.3 on the negative integer times.
Once a path with positive speed passes the second location, ordering bounds
the speeds there at all sufficiently distant times. -/
theorem no_two_positive {X Y : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hn : ∀ n, Measurable (Y n))
    (hs : ∀ n, IdentDistrib (fun ω => (X n ω,Y n ω)) (fun ω => (X 0 ω,Y 0 ω)) P P)
    (he : ∀ᵐ ω ∂P, ∀ n, 0 < X n ω → ∀ᶠ m in atTop, Y m ω ≤ X n ω) :
    ∀ᵐ ω ∂P, 0 < X 0 ω → Y 0 ω ≤ X 0 ω := by
  let A (q : ℚ) (n : ℕ) := {ω | 0 < X n ω ∧ X n ω < q ∧ (q : ℝ) < Y n ω}
  have hz (q : ℚ) : P (A q 0) = 0 := by
    refine stationary_escape (A := A q) (fun n =>
      (measurableSet_lt measurable_const (hm n)).inter
        ((measurableSet_lt (hm n) measurable_const).inter
          (measurableSet_lt measurable_const (hn n)))) (fun n => ?_) ?_
    · exact (hs n).measure_mem_eq (show MeasurableSet
        {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < q ∧ (q : ℝ) < z.2} from
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd)))
    · filter_upwards [he] with ω hw
      by_cases hx : ∃ n, ω ∈ A q n
      · obtain ⟨n,hx⟩ := hx
        filter_upwards [hw n hx.1] with m hle
        exact fun hy => hy.2.2.not_ge (hle.trans hx.2.1.le)
      · exact .of_forall fun n hn => hx ⟨n,hn⟩
  filter_upwards [ae_all_iff.mpr (fun q => measure_eq_zero_iff_ae_notMem.mp (hz q))] with ω hw
  intro h
  by_contra! hlt
  obtain ⟨q,hq,hr⟩ := exists_rat_btwn hlt
  exact hw q ⟨h,hq,hr⟩

/-- Times n, m and r here represent the slices at −n, −m and −r.
The order assumption is the consequence of consistency for rightmost exits. -/
theorem ordered_speeds {g k : ℕ → ℕ → ℝ} {D E : ℕ → ℝ} {y : ℝ}
    (hg : ∀ n, Tendsto (fun r : ℕ => g n r / (r:ℝ)) atTop (𝓝 (D n)))
    (hk : ∀ n, Tendsto (fun r : ℕ => k n r / (r:ℝ)) atTop (𝓝 (E n)))
    (ho : ∀ n m, n < m → y < g n m → ∀ᶠ r in atTop, k m r ≤ g n r)
    (n : ℕ) (hn : 0 < D n) : ∀ᶠ m in atTop, E m ≤ D n := by
  have hl := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hn)
  filter_upwards [eventually_gt_atTop n,(hg n).eventually (Ioi_mem_nhds (half_lt_self hn)),
    hl.eventually (eventually_gt_atTop y)] with m hm hd hy
  have hp : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le n).trans_lt hm
  have he : y < g n m := lt_trans hy ((lt_div_iff₀ hp).mp hd)
  exact le_of_tendsto_of_tendsto (hk m) (hg n)
    ((ho n m hm he).mono fun r hr => div_le_div_of_nonneg_right hr (Nat.cast_nonneg _))

theorem no_two_negative {X Y : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hn : ∀ n, Measurable (Y n))
    (hs : ∀ n, IdentDistrib (fun ω => (X n ω,Y n ω)) (fun ω => (X 0 ω,Y 0 ω)) P P)
    (he : ∀ᵐ ω ∂P, ∀ n, Y n ω < 0 → ∀ᶠ m in atTop, Y n ω ≤ X m ω) :
    ∀ᵐ ω ∂P, Y 0 ω < 0 → Y 0 ω ≤ X 0 ω := by
  have h := no_two_positive (X := fun n ω => -Y n ω) (Y := fun n ω => -X n ω)
    (P := P) (fun n => (hn n).neg) (fun n => (hm n).neg)
    (fun n => (hs n).comp (measurable_snd.neg.prodMk measurable_fst.neg))
  simpa only [neg_pos,neg_le_neg_iff] using h (by simpa only [neg_pos,neg_le_neg_iff] using he)

/-- The spatial ordering and the one-speed conclusions force both tails
to be constant, including the possibility of an extreme speed equal to zero. -/
theorem constant_speed_tails {v : ℝ → ℝ} (hm : Monotone v)
    (hp : ∀ x y : ℚ, 0 < v x → v y ≤ v x)
    (hn : ∀ x y : ℚ, v y < 0 → v y ≤ v x) :
    ∃ a b, a ≤ b ∧ (∀ᶠ x in atBot, v x = a) ∧ ∀ᶠ x in atTop, v x = b := by
  have ht : ∃ b, ∀ᶠ x in atTop, v x = b := by
    by_cases he : ∃ q : ℚ, 0 < v q
    · obtain ⟨q,hq⟩ := he
      refine ⟨v q,?_⟩
      filter_upwards [eventually_ge_atTop (q:ℝ)] with x hx
      obtain ⟨r,hr⟩ := exists_rat_gt x
      exact le_antisymm ((hm hr.le).trans (hp q r hq)) (hm hx)
    push Not at he
    by_cases hz : ∃ q : ℚ, v q = 0
    · obtain ⟨q,hq⟩ := hz
      refine ⟨0,?_⟩
      filter_upwards [eventually_ge_atTop (q:ℝ)] with x hx
      obtain ⟨r,hr⟩ := exists_rat_gt x
      exact le_antisymm ((hm hr.le).trans (he r)) (hq ▸ hm hx)
    refine ⟨v (0:ℚ),?_⟩
    filter_upwards [eventually_ge_atTop ((0:ℚ):ℝ)] with x hx
    obtain ⟨r,hr⟩ := exists_rat_gt x
    exact le_antisymm ((hm hr.le).trans (hn 0 r ((he r).lt_of_ne (fun h => hz ⟨r,h⟩)))) (hm hx)
  have hb : ∃ a, ∀ᶠ x in atBot, v x = a := by
    by_cases he : ∃ q : ℚ, v q < 0
    · obtain ⟨q,hq⟩ := he
      refine ⟨v q,?_⟩
      filter_upwards [eventually_le_atBot (q:ℝ)] with x hx
      obtain ⟨r,hr⟩ := exists_rat_lt x
      exact le_antisymm (hm hx) ((hn r q hq).trans (hm hr.le))
    push Not at he
    by_cases hz : ∃ q : ℚ, v q = 0
    · obtain ⟨q,hq⟩ := hz
      refine ⟨0,?_⟩
      filter_upwards [eventually_le_atBot (q:ℝ)] with x hx
      obtain ⟨r,hr⟩ := exists_rat_lt x
      exact le_antisymm (hq ▸ hm hx) ((he r).trans (hm hr.le))
    refine ⟨v (0:ℚ),?_⟩
    filter_upwards [eventually_le_atBot ((0:ℚ):ℝ)] with x hx
    obtain ⟨r,hr⟩ := exists_rat_lt x
    exact le_antisymm (hm hx) ((hp r 0 ((he r).lt_of_ne (fun h => hz ⟨r,h.symm⟩))).trans (hm hr.le))
  obtain ⟨a,ha⟩ := hb
  obtain ⟨b,hb⟩ := ht
  obtain ⟨x,hx⟩ := ha.exists
  obtain ⟨y,hy,hxy⟩ := (hb.and (eventually_ge_atTop x)).exists
  exact ⟨a,b,hx ▸ hy ▸ hm hxy,ha,hb⟩

/-- Reduction of the two-tail conclusion of Lemma 4.3 to consistent ordered
paths with stationary two-point speed laws at integer time slices. -/
theorem stationary_speed_tails {D : ℕ → Ω → ℝ → ℝ} {g : Ω → ℕ → ℝ → ℕ → ℝ}
    (hm : ∀ n (x : ℚ), Measurable (fun ω => D n ω x))
    (hs : ∀ n (x y : ℚ), IdentDistrib (fun ω => (D n ω x,D n ω y))
      (fun ω => (D 0 ω x,D 0 ω y)) P P)
    (hd : ∀ᵐ ω ∂P, Monotone (D 0 ω))
    (ht : ∀ᵐ ω ∂P, ∀ n (x : ℚ),
      Tendsto (fun r : ℕ => g ω n x r / (r:ℝ)) atTop (𝓝 (D n ω x)))
    (ho : ∀ᵐ ω ∂P, ∀ n m, n < m → ∀ x y : ℚ,
      ((y : ℝ) < g ω n x m → ∀ᶠ r in atTop, g ω m y r ≤ g ω n x r) ∧
      (g ω n x m < (y : ℝ) → ∀ᶠ r in atTop, g ω n x r ≤ g ω m y r)) :
    ∀ᵐ ω ∂P, ∃ a b, a ≤ b ∧ (∀ᶠ x in atBot, D 0 ω x = a) ∧
      ∀ᶠ x in atTop, D 0 ω x = b := by
  have hp (x y : ℚ) : ∀ᵐ ω ∂P, 0 < D 0 ω x → D 0 ω y ≤ D 0 ω x := by
    refine no_two_positive (fun n => hm n x) (fun n => hm n y) (fun n => hs n x y) ?_
    filter_upwards [ht,ho] with ω hw he
    exact ordered_speeds (y := (y:ℝ)) (fun n => hw n x) (fun n => hw n y)
      (fun n m hnm => (he n m hnm x y).1)
  have hn (x y : ℚ) : ∀ᵐ ω ∂P, D 0 ω y < 0 → D 0 ω y ≤ D 0 ω x := by
    refine no_two_negative (fun n => hm n x) (fun n => hm n y) (fun n => hs n x y) ?_
    filter_upwards [ht,ho] with ω hw he
    have ht' (n : ℕ) (a : ℚ) : Tendsto (fun r : ℕ => -g ω n a r / (r:ℝ))
        atTop (𝓝 (-D n ω a)) := by simpa only [neg_div] using (hw n a).neg
    have h := ordered_speeds (y := -(x:ℝ)) (fun n => ht' n y) (fun n => ht' n x)
      (fun n m hnm hxy => ((he n m hnm y x).2 (neg_lt_neg_iff.mp hxy)).mono
        fun _ hr => neg_le_neg hr)
    simpa only [neg_pos,neg_le_neg_iff] using h
  filter_upwards [hd,ae_all_iff.mpr (fun x => ae_all_iff.mpr (hp x)),
    ae_all_iff.mpr (fun x => ae_all_iff.mpr (hn x))] with ω hw h₁ h₂
  exact constant_speed_tails hw h₁ h₂

end Shocks
end
