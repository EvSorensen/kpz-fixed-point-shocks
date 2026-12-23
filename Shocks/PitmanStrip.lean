import Shocks.PitmanEntrance

/-! At a fixed transformed height the driver fills the interval
between the two signed radii uniformly. We state this as an equality
of measures, so the next increment can be appended by a product. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal

noncomputable section
namespace Shocks

def stripLaw (k : ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) :=
  ((volume.prod volume).restrict {z : ℝ × ℝ | |z.1| < z.2}).withDensity (fun z => k z.2)

theorem stripLaw_apply {k : ℝ → ℝ≥0∞} (hk : Measurable k)
    {s : Set ℝ} (hs : MeasurableSet s) (R : ℝ) :
    stripLaw k (s ×ˢ Iio R) = ∫⁻ x in s ∩ Ioo (-R) R, ∫⁻ y in Ioo |x| R, k y := by
  classical
  let A := (s ×ˢ Iio R) ∩ {z : ℝ × ℝ | |z.1| < z.2}
  have hm : MeasurableSet A := (hs.prod measurableSet_Iio).inter
    (measurableSet_lt (show Measurable (fun p : ℝ × ℝ => |p.1|) from continuous_fst.abs.measurable) measurable_snd)
  rw [stripLaw,withDensity_apply _ (hs.prod measurableSet_Iio),
    Measure.restrict_restrict (hs.prod measurableSet_Iio),← lintegral_indicator hm,
    lintegral_prod (A.indicator (fun z => k z.2)) ((hk.comp measurable_snd).indicator hm).aemeasurable,
    ← lintegral_indicator (hs.inter measurableSet_Ioo)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s ∩ Ioo (-R) R
  · rw [indicator_of_mem hx,← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro y
    have he : (x,y) ∈ A ↔ y ∈ Ioo |x| R := by
      simp [A,hx.1,and_comm]
    by_cases hy : y ∈ Ioo |x| R
    · rw [indicator_of_mem (he.mpr hy),indicator_of_mem hy]
    · rw [indicator_of_notMem (mt he.mp hy),indicator_of_notMem hy]
  · rw [indicator_of_notMem hx,← lintegral_zero (μ := (volume : Measure ℝ))]
    apply lintegral_congr
    intro y
    apply indicator_of_notMem
    rintro ⟨⟨hxs,hy⟩,hx'⟩
    exact hx ⟨hxs,abs_lt.mp (lt_trans hx' hy)⟩

theorem measurable_entranceDensity (T : ℝ≥0) : Measurable (entranceDensity T) := by
  unfold entranceDensity gaussianPDFReal
  fun_prop

theorem pitman_entrance_law {T : ℝ≥0} (ht : 0 < T) :
    HasLaw (fun w : WienerPath => (w T,pitmanPath w T)) (stripLaw (entranceDensity T))
      wiener := by
  have hm : Measurable (fun w : WienerPath => (w T,pitmanPath w T)) :=
    (ContinuousMap.measurable_eval _).prodMk
      ((ContinuousMap.measurable_eval _).comp continuous_pitmanPath.measurable)
  refine ⟨hm.aemeasurable,joint_Iio_ext ?_⟩
  intro s hs R
  rw [Measure.map_apply hm (hs.prod measurableSet_Iio),
    stripLaw_apply (measurable_entranceDensity T) hs R]
  exact pitman_entrance ht hs R

def pitmanStep (r : ℝ) (T : ℝ≥0) (p : ℝ × WienerPath) :=
  (p.1+p.2 T,nextPitman r p.1 (p.2 T) (recordValue p.2 T))

theorem measurable_pitmanStep (r : ℝ) (T : ℝ≥0) : Measurable (pitmanStep r T) := by
  have hm : Measurable (fun p : ℝ × WienerPath => recordValue p.2 T) :=
    recordValue_continuous.measurable.comp (measurable_snd.prodMk measurable_const)
  unfold pitmanStep nextPitman
  fun_prop

def killedDensity (T : ℝ≥0) (r y : ℝ) := gaussianPDF r T y - gaussianPDF (-r) T y

theorem pitman_transition_law {T : ℝ≥0} (ht : 0 < T) {r : ℝ} (hr : 0 ≤ r) :
    ((volume.restrict (Ioo (-r) r)).prod wiener).map (pitmanStep r T) =
      stripLaw (killedDensity T r) := by
  have hm := measurable_pitmanStep r T
  have hk : Measurable (killedDensity T r) :=
    (measurable_gaussianPDF _ _).sub (measurable_gaussianPDF _ _)
  apply joint_Iio_ext
  intro s hs R
  rw [Measure.map_apply hm (hs.prod measurableSet_Iio),
    Measure.prod_apply (hm (hs.prod measurableSet_Iio)),stripLaw_apply hk hs R]
  exact pitman_mixture ht hr hs R

end Shocks
end
