import Shocks.Slopes
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

open Set Filter Topology MeasureTheory

noncomputable section
namespace Shocks

/-- Forgetting the parabolic suprema does not lose Borel information. -/
theorem path_embedding : MeasurableEmbedding path :=
  continuous_path.measurableEmbedding path_injective

theorem measurable_iff_eval {Ω : Type*} [MeasurableSpace Ω] {f : Ω → CFP} :
    Measurable f ↔ ∀ x, Measurable (fun ω => path (f ω) x) := by
  rw [← path_embedding.measurable_comp_iff,ContinuousMap.measurable_iff_eval]
  rfl

/-- Simultaneous convergence of the two tails is a countable intersection
of countable unions of closed sets. The divisor may be x or |x|. -/
theorem measurableSet_tails (g : ℝ → ℝ) (d : ℝ) :
    MeasurableSet {p : CFP | ∀ l ∈ ({atTop,atBot} : Set (Filter ℝ)),
      Tendsto (fun x => path p x / g x) l (𝓝 d)} := by
  let K (n k : ℕ) := {p : CFP | ∀ x : ℝ, (k : ℝ) ≤ |x| →
    dist (path p x / g x) d ≤ weight n}
  have hc (n k : ℕ) : IsClosed (K n k) := by
    simp only [K,ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_le ((((continuous_eval_const x).comp continuous_path).div_const
      (g x)).dist continuous_const) continuous_const
  suffices {p : CFP | ∀ l ∈ ({atTop,atBot} : Set (Filter ℝ)),
      Tendsto (fun x => path p x / g x) l (𝓝 d)} = ⋂ n, ⋃ k, K n k by
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => (hc n k).measurableSet
  ext p
  simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
  constructor
  · intro h n
    obtain ⟨a,ha⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (h atTop (by simp)) _ (weight_pos n))
    obtain ⟨b,hb⟩ := eventually_atBot.mp
      (Metric.tendsto_nhds.mp (h atBot (by simp)) _ (weight_pos n))
    obtain ⟨k,hk⟩ := exists_nat_gt (max a (-b))
    refine ⟨k,fun x hx => ?_⟩
    have hh := hk.trans_le hx
    rcases le_total 0 x with hpos|hneg
    · rw [abs_of_nonneg hpos] at hh
      exact (ha x ((le_max_left _ _).trans hh.le)).le
    · rw [abs_of_nonpos hneg] at hh
      exact (hb x (neg_le_neg_iff.mp ((le_max_right _ _).trans hh.le))).le
  · intro h l hl
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := small_weight hε
    obtain ⟨k,hk⟩ := h n
    have hab : Tendsto (fun x : ℝ => |x|) l atTop := by
      simp only [mem_insert_iff,mem_singleton_iff] at hl
      rcases hl with rfl|rfl
      · exact tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id
      · exact tendsto_atTop_mono (fun x : ℝ => neg_le_abs x) tendsto_neg_atBot_atTop
    filter_upwards [hab.eventually (eventually_ge_atTop (k : ℝ))] with x hx
    exact (hk x hx).trans_lt hn

theorem measurableSet_V (θ : ℝ) : MeasurableSet (V θ) :=
  measurableSet_tails (fun x => |x|) (2*θ)

theorem measurableSet_Y (θ : ℝ) : MeasurableSet (Y θ) :=
  (measurableSet_tails id (-(2*θ))).prod (measurableSet_tails id (2*θ))

theorem isClosed_increment_order :
    IsClosed {p : CFP × CFP | Monotone (fun x => path p.2 x - path p.1 x)} := by
  have hc (x : ℝ) : Continuous (fun p : CFP × CFP => path p.2 x - path p.1 x) :=
    ((continuous_eval_const x).comp (continuous_path.comp continuous_snd)).sub
      ((continuous_eval_const x).comp (continuous_path.comp continuous_fst))
  simp only [Monotone,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (hc x) (hc y)

theorem measurableSet_X (θ : ℝ) : MeasurableSet (X θ) :=
  (measurableSet_Y θ).inter isClosed_increment_order.measurableSet

theorem isClosed_pinned : IsClosed pinned :=
  isClosed_eq ((continuous_eval_const 0).comp continuous_path) continuous_const

theorem measurableSet_V₀ (θ : ℝ) : MeasurableSet (V₀ θ) :=
  (measurableSet_V θ).inter isClosed_pinned.measurableSet

theorem measurableSet_Y₀ (θ : ℝ) : MeasurableSet (Y₀ θ) :=
  (measurableSet_Y θ).inter (isClosed_pinned.prod isClosed_pinned).measurableSet

theorem measurableSet_X₀ (θ : ℝ) : MeasurableSet (X₀ θ) :=
  (measurableSet_X θ).inter (isClosed_pinned.prod isClosed_pinned).measurableSet

end Shocks
end
