import Shocks.WeakWindows
import StationaryHorizon.WienerRestart

/-! Convergence of path laws by stopping on deterministic windows. -/

open MeasureTheory Filter Set Topology StationaryHorizon
open scoped NNReal ENNReal
noncomputable section
namespace Shocks

theorem continuous_stopAt (T : ℝ≥0) : Continuous (stopAt T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.eval (continuous_snd.min continuous_const)

theorem stopAt_nested {s t : ℝ≥0} (h : s ≤ t) (w : WienerPath) :
    stopAt s (stopAt t w) = stopAt s w := by
  ext u
  exact congrArg w (min_eq_left ((min_le_right u s).trans h))

theorem stopAt_tendsto (f : ℕ → WienerPath) (w : WienerPath) :
    Tendsto (fun n : ℕ => stopAt n (f n)) atTop (𝓝 w) ↔ Tendsto f atTop (𝓝 w) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  apply forall_congr'
  intro K
  apply forall_congr'
  intro hk
  obtain ⟨b,hb⟩ := hk.bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt b
  rw [Metric.tendstoUniformlyOn_iff,Metric.tendstoUniformlyOn_iff]
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro _
  apply eventually_congr
  filter_upwards [eventually_ge_atTop m] with n hn
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  have h : x ≤ (n:ℝ≥0) := (hb hx).trans (hm.le.trans (by exact_mod_cast hn))
  simp only [stopAt,ContinuousMap.coe_mk,min_eq_left h]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem weak_of_stopped {P : ι → ProbabilityMeasure WienerPath} {μ : ProbabilityMeasure WienerPath}
    (hw : ∀ n : ℕ, Tendsto (fun i => (P i).map (stopAt n)) l (𝓝 (μ.map (stopAt n)))) :
    Tendsto P l (𝓝 μ) :=
  weak_of_windows (fun n => stopAt n) (fun _ => continuous_stopAt _)
    (fun _ _ h => stopAt_nested (by exact_mod_cast h)) stopAt_tendsto hw

def stopBoth (n : ℕ) := Prod.map (stopAt n) (stopAt n)

theorem continuous_stopBoth (n : ℕ) : Continuous (stopBoth n) :=
  (continuous_stopAt n).prodMap (continuous_stopAt n)

theorem weak_of_stopped_pair {P : ι → ProbabilityMeasure (WienerPath × WienerPath)}
    {μ : ProbabilityMeasure (WienerPath × WienerPath)}
    (hw : ∀ n : ℕ, Tendsto (fun i => (P i).map (stopBoth n)) l (𝓝 (μ.map (stopBoth n)))) :
    Tendsto P l (𝓝 μ) := by
  refine weak_of_windows stopBoth continuous_stopBoth ?_ ?_ hw
  · intro n m h x
    have hn : (n:ℝ≥0) ≤ m := by exact_mod_cast h
    exact Prod.ext (stopAt_nested hn _) (stopAt_nested hn _)
  intro f x
  constructor
  · intro h
    exact ((stopAt_tendsto (fun n => (f n).1) x.1).mp h.fst_nhds).prodMk_nhds
      ((stopAt_tendsto (fun n => (f n).2) x.2).mp h.snd_nhds)
  intro h
  exact ((stopAt_tendsto (fun n => (f n).1) x.1).mpr h.fst_nhds).prodMk_nhds
    ((stopAt_tendsto (fun n => (f n).2) x.2).mpr h.snd_nhds)

end Shocks
end
