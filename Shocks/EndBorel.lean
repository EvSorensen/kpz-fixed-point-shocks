import Shocks.Conserved

open MeasureTheory Set Filter Topology

noncomputable section
namespace Shocks

/-- Read the two half-slopes from integer evaluations. Off the set of
convergent profiles these values have no prescribed meaning. -/
def inferEnds (p : CFP) : CFP × ℝ × ℝ :=
  (p, (limsup (fun n : ℕ => path p (-n) / (-(n:ℝ))) atTop) / 2,
      (limsup (fun n : ℕ => path p n / (n:ℝ)) atTop) / 2)

theorem measurable_inferEnds : Measurable inferEnds := by
  have h (u : ℕ → ℝ) : Measurable (fun p : CFP =>
      (limsup (fun n => path p (u n) / u n) atTop) / 2) :=
    (Measurable.limsup (fun n =>
      ((continuous_eval_const (u n)).comp continuous_path).measurable.div_const (u n))).div_const 2
  exact measurable_id.prodMk ((h (fun n => -n)).prodMk (h Nat.cast))

theorem EndSlopes.infer {p : CFP} {a b : ℝ} (h : EndSlopes p a b) :
    inferEnds p = (p,a,b) := by
  have hl := h.1.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hr := h.2.comp tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => path p (-n) / (-(n:ℝ))) atTop (𝓝 (2*a)) at hl
  change Tendsto (fun n : ℕ => path p n / (n:ℝ)) atTop (𝓝 (2*b)) at hr
  rw [inferEnds,hl.limsup_eq,hr.limsup_eq]
  congr 2 <;> ring

theorem measurableSet_endSlopes :
    MeasurableSet {z : CFP × ℝ × ℝ | EndSlopes z.1 z.2.1 z.2.2} := by
  let K (n k : ℕ) := {z : CFP × ℝ × ℝ | ∀ x : ℝ, (k:ℝ) ≤ x →
    dist (path z.1 (-x) / -x) (2*z.2.1) ≤ weight n ∧
    dist (path z.1 x / x) (2*z.2.2) ≤ weight n}
  have hc (n k : ℕ) : IsClosed (K n k) := by
    simp only [K,ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
    · exact isClosed_le (((((continuous_eval_const (-x)).comp continuous_path).comp
        continuous_fst).div_const (-x)).dist
          (continuous_const.mul (continuous_fst.comp continuous_snd))) continuous_const
    · exact isClosed_le (((((continuous_eval_const x).comp continuous_path).comp
        continuous_fst).div_const x).dist
          (continuous_const.mul (continuous_snd.comp continuous_snd))) continuous_const
  suffices {z : CFP × ℝ × ℝ | EndSlopes z.1 z.2.1 z.2.2} = ⋂ n, ⋃ k, K n k by
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => (hc n k).measurableSet
  ext z
  simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
  constructor
  · intro h n
    obtain ⟨a,ha⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp h.1 _ (weight_pos n))
    obtain ⟨b,hb⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h.2 _ (weight_pos n))
    obtain ⟨k,hk⟩ := exists_nat_gt (max (-a) b)
    refine ⟨k,fun x hx => ?_⟩
    have hd := hk.trans_le hx
    exact ⟨(ha _ (by linarith [le_max_left (-a) b])).le,
      (hb _ ((le_max_right (-a) b).trans hd.le)).le⟩
  · intro h
    constructor
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := small_weight hε
      obtain ⟨k,hk⟩ := h n
      filter_upwards [eventually_le_atBot (-(k:ℝ))] with x hx
      simpa only [neg_neg] using ((hk (-x) (by linarith)).1.trans_lt hn)
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := small_weight hε
      obtain ⟨k,hk⟩ := h n
      filter_upwards [eventually_ge_atTop (k:ℝ)] with x hx
      exact (hk x hx).2.trans_lt hn

theorem measurableSet_ordered_ends :
    MeasurableSet {p : CFP | ∃ a b, a ≤ b ∧ EndSlopes p a b} := by
  let A := {z : CFP × ℝ × ℝ | z.2.1 ≤ z.2.2} ∩
    {z : CFP × ℝ × ℝ | EndSlopes z.1 z.2.1 z.2.2}
  have he : {p : CFP | ∃ a b, a ≤ b ∧ EndSlopes p a b} = inferEnds ⁻¹' A := by
    ext p
    constructor
    · rintro ⟨a,b,hab,h⟩
      rw [mem_preimage,h.infer]
      exact ⟨hab,h⟩
    · exact fun h => ⟨_,_,h.1,h.2⟩
  rw [he]
  exact measurable_inferEnds ((measurableSet_le measurable_snd.fst measurable_snd.snd).inter
    measurableSet_endSlopes)

end Shocks
end
