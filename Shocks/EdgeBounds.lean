import Shocks.SampleComparison

/-! Divergence of both distances to the boundary, for the tilted
law and the level-sampled law. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {a : ℝ} {T : ℝ≥0}

def edgeEvent (K T : ℝ≥0) : Set WienerPath :=
  {w | firstMax T w < K ∨ T - firstMax T w < K}

theorem measurableSet_edgeEvent (K T : ℝ≥0) : MeasurableSet (edgeEvent K T) :=
  (measurableSet_lt (measurable_firstMax T) measurable_const).union
    (measurableSet_lt (show Measurable (fun w => T - firstMax T w) by
      have := measurable_firstMax T
      fun_prop).coe_nnreal_real measurable_const)

theorem firstBy_stopped (ha : 0 < a) (T t : ℝ≥0) :
    (stoppedLaw ha T).toMeasure.real (firstBy T t) =
      (tiltedDriver ha.le T).toMeasure.real (firstBy T t) := by
  have he : stopAt T ⁻¹' firstBy T t = firstBy T t := by
    ext w
    simp only [firstBy,mem_preimage,mem_ofPred_eq,firstMax_stopAt]
  rw [stoppedLaw,Measure.real_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (stopAt_measurable T) (measurableSet_firstBy T t),he]
  rfl

theorem edgeEvent_small (ha : 0 < a) (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (stoppedLaw ha T).toMeasure.real (edgeEvent K T) ≤ ε := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (show (0:ℝ) < ε/4 by positivity) zero_lt_one)
  have hdε := (lt_min_iff.mp hd').1
  have hd1 := (lt_min_iff.mp hd').2
  let s : ℝ≥0 := ⟨d,hd.le⟩
  let u : ℝ≥0 := ⟨1-d,sub_nonneg.mpr hd1.le⟩
  have hs : 0 < s := hd
  have hu : 0 < u := sub_pos.mpr hd1
  have h₁ := fraction_firstBy ha hs (show s ≤ 1 from hd1.le)
  have h₂ := fraction_firstBy ha hu (show u ≤ 1 from sub_le_self _ hd.le)
  have hh := (tendsto_id.const_mul_atTop hs).eventually (eventually_ge_atTop K)
  filter_upwards [hh,h₁.eventually (gt_mem_nhds (show (s:ℝ)< ε/2 by change d < _; linarith)),
    h₂.eventually (lt_mem_nhds (show 1-ε/2 < (u:ℝ) by change _ < 1-d; linarith))]
      with T hK hL hR
  have hsub : edgeEvent K T ⊆ firstBy T (s*T) ∪ (firstBy T (u*T))ᶜ := by
    intro w h
    rcases h with h|h
    · exact Or.inl (h.le.trans hK)
    apply Or.inr
    change ¬firstMax T w ≤ u*T
    intro h'
    have hlt : T < K + firstMax T w := (tsub_lt_iff_right (firstMax_spec T w).1).mp h
    have he : s*T + u*T = T := by
      rw [← add_mul,show s+u = 1 by ext; change d+(1-d) = (1:ℝ); ring,one_mul]
    exact hlt.not_ge ((add_le_add hK h').trans_eq he)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [probReal_compl_eq_one_sub (measurableSet_firstBy T _),firstBy_stopped,firstBy_stopped]
  linarith

theorem sampled_edge_small (ha : 0 < a) (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (sampleStopped ha T).toMeasure.real (edgeEvent K T) ≤ ε := by
  filter_upwards [edgeEvent_small ha K (half_pos hε),eventually_gt_atTop (0:ℝ≥0),
    (tiltMass_inv_limit ha).eventually (gt_mem_nhds (half_pos hε))] with T h ht hm
  linarith [(abs_le.mp (stopped_error ha ht (edgeEvent K T))).1]

end Shocks
end
