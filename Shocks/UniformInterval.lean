import Shocks.UnitCDF
import Shocks.RecordModel

open MeasureTheory ProbabilityTheory PathLaws Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

def uniformInterval : ProbabilityMeasure ℝ := ⟨unitUniform,inferInstance⟩

theorem uniformInterval_cdf (x : ℝ) :
    uniformInterval.toMeasure.real (Iic x) = max (min x 1) 0 := by
  have he : Iic x ∩ Ioc 0 1 = Ioc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
    tauto
  change (volume.restrict (Ioc (0:ℝ) 1) (Iic x)).toReal = _
  rw [Measure.restrict_apply measurableSet_Iic,he,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal']

theorem uniformInterval_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (P : ι → ProbabilityMeasure ℝ)
    (hs : ∀ i, ∀ᵐ x ∂(P i).toMeasure, x ∈ Icc 0 1)
    (hp : ∀ x : ℝ, 0 < x → x ≤ 1 →
      Tendsto (fun i => (P i).toMeasure.real (Iic x)) l (𝓝 x)) :
    Tendsto P l (𝓝 uniformInterval) := by
  apply unit_cdf_limit P uniformInterval hs
  intro x
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp
  change Tendsto (fun i => (P i).toMeasure.real (Iic x)) l
    (𝓝 (uniformInterval.toMeasure.real (Iic x)))
  rw [uniformInterval_cdf]
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_right ((min_le_left _ _).trans h)]
    apply tendsto_order.mpr
    constructor
    · exact fun _ h' => Eventually.of_forall fun _ => h'.trans_le measureReal_nonneg
    intro b hb
    obtain ⟨s,hs₀,hs₁⟩ := exists_between (lt_min hb zero_lt_one)
    filter_upwards [(hp s hs₀ (lt_min_iff.mp hs₁).2.le).eventually (gt_mem_nhds
      (lt_min_iff.mp hs₁).1)] with i hi
    exact lt_of_le_of_lt (measureReal_mono (Iic_subset_Iic.mpr (h.trans hs₀.le))) hi
  rcases le_total x 1 with h'|h'
  · rw [min_eq_left h',max_eq_left h.le]
    exact hp x h h'
  rw [min_eq_right h',max_eq_left zero_le_one]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hp 1 zero_lt_one le_rfl)
    tendsto_const_nhds (fun i => measureReal_mono (Iic_subset_Iic.mpr h')) fun _ => measureReal_le_one

end Shocks
end
