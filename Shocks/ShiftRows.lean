import Shocks.PastRows

/-! Recenter the input rows at a deterministic location. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues StationaryHorizon Filter Set Topology Real
open scoped NNReal
noncomputable section
namespace Shocks

def shiftRows (t : ℝ) := Prod.map (affinePath 1 1 t 0) (affinePath 1 1 t 0)

theorem shiftRow_law {μ : Measure PinnedPath} [IsProbabilityMeasure μ] {m : ℝ}
    (hb : is_two_sided_brownian_with_drift Subtype.val μ 2 m) (t : ℝ) :
    MeasurePreserving (affinePath 1 1 t 0) μ μ := by
  have h := affine_brownian (B := id) zero_lt_one zero_lt_one t 0 hb
  simp only [one_pow,one_mul,add_zero,id_eq] at h
  have he := identDistrib_two_sided_brownian_with_drift_provider _ _ _ _ _ _ h hb
  have hp : MeasurableSet {p : C(ℝ,ℝ) | p 0 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  refine ⟨measurable_affinePath _ _ _ _,?_⟩
  apply (MeasurableEmbedding.subtype_coe hp).map_injective
  exact (Measure.map_map (show Measurable (Subtype.val : PinnedPath → C(ℝ,ℝ)) from
    measurable_subtype_coe) (measurable_affinePath 1 1 t 0)).trans he.map_eq

theorem shiftRows_law {μ ν : Measure PinnedPath} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m n : ℝ} (ha : is_two_sided_brownian_with_drift Subtype.val μ 2 m)
    (hb : is_two_sided_brownian_with_drift Subtype.val ν 2 n) (t : ℝ) :
    MeasurePreserving (shiftRows t) (μ.prod ν) (μ.prod ν) :=
  (shiftRow_law ha t).prod (shiftRow_law hb t)

theorem shiftRow_eq (t : ℝ) (B : PinnedPath) :
    (affinePath 1 1 t 0 B).val = viewAt t B.val := by
  ext x
  simp [affinePath_apply,viewAt,recenter,add_comm]

theorem queue_shift {p : InputRows} {a b : ℝ}
    (ha : has_left_slope p.1 a) (hb : has_left_slope p.2 b) (hab : a < b) (t : ℝ) :
    queuePair (shiftRows t p) = pairAt t (queuePair p) := by
  refine Prod.ext (shiftRow_eq _ _) ?_
  change (queue (affinePath 1 1 t 0 p.1,affinePath 1 1 t 0 p.2)).2.val = _
  rw [affine_queue zero_lt_one zero_lt_one t 0 ha hb hab]
  exact shiftRow_eq _ _

def pastAt (t : ℝ) (p : InputRows) := leftSide (viewAt t p.1.val)

theorem continuous_pastAt : Continuous (Function.uncurry pastAt) :=
  continuous_leftSide.comp (continuous_viewAt.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd.fst)))

theorem pastTest_shift {p : InputRows} {a b : ℝ}
    (ha : has_left_slope p.1 a) (hb : has_left_slope p.2 b) (hab : a < b) (s u t : ℝ) :
    pastTest (s-t) (u-t) (shiftRows t p) =
      (pastAt t p,gapAt (queuePair p) u - gapAt (queuePair p) s) := by
  unfold pastTest
  rw [queue_shift ha hb hab,gapAt_pairAt,gapAt_pairAt,add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right]
  change (leftSide (affinePath 1 1 t 0 p.1).val,_) = _
  rw [shiftRow_eq]
  rfl

theorem freshRight_shift (θ t : ℝ) (p : InputRows) :
    rightModel θ (splitLines (-θ) θ (shiftRows t p)).2 = freshRight t p := by
  rw [rightModel_eq]
  change rightProfile (rightSide (affinePath 1 1 t 0 p.1).val,rightSide (affinePath 1 1 t 0 p.2).val) = _
  rw [shiftRow_eq,shiftRow_eq]
  rfl

end Shocks
end
