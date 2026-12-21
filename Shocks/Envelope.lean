import Shocks.Slopes
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory Filter Set Topology

noncomputable section
namespace Shocks

/-- The envelope in Lemma 5.1(iv), with d = 4θ. -/
def envelope (d ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨆ x : ℝ, |f x - f 0 - d*x| - ε*|x|

variable {d ε : ℝ} {f : ℝ → ℝ}

theorem envelope_bdd (hf : Continuous f) (hs : Slopes f d) (he : 0 < ε) :
    BddAbove (range (fun x => |f x - f 0 - d*x| - ε*|x|)) := by
  let g := fun x : ℝ => |f x - f 0 - d*x| - ε*|x|
  have hu (x : ℝ) (hx : x ≠ 0) (h : |f x / x - d| < ε) : g x ≤ |f 0| := by
    have h₁ := mul_le_mul_of_nonneg_right h.le (abs_nonneg x)
    rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hx] at h₁
    have h₂ := abs_sub (f x - d*x) (f 0)
    rw [sub_right_comm] at h₂
    dsimp [g]
    linarith only [h₁,h₂]
  have ht (l : Filter ℝ) (hl : l ∈ ({atTop,atBot} : Set (Filter ℝ))) :
      ∀ᶠ x in l, |f x / x - d| < ε := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hs l hl) ε he
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((ht atTop (by simp)).and (eventually_gt_atTop 0))
  obtain ⟨s,hs'⟩ := eventually_atBot.mp ((ht atBot (by simp)).and (eventually_lt_atBot 0))
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a := s) (b := r)).image hg).bddAbove
  refine ⟨max A |f 0|,?_⟩
  rintro _ ⟨x,rfl⟩
  rcases le_total r x with hx|hx
  · exact le_max_of_le_right (hu x (hr x hx).2.ne' (hr x hx).1)
  rcases le_total x s with hy|hy
  · exact le_max_of_le_right (hu x (hs' x hy).2.ne (hs' x hy).1)
  exact le_max_of_le_left (hA (mem_image_of_mem g ⟨hy,hx⟩))

theorem le_envelope (hf : Continuous f) (hs : Slopes f d) (he : 0 < ε) (x : ℝ) :
    |f x - f 0 - d*x| - ε*|x| ≤ envelope d ε f :=
  le_ciSup (envelope_bdd hf hs he) x

theorem crossing_zero (hd : 0 < d) (hf : Continuous f) (hm : Monotone f) (hs : Slopes f d) :
    Crossing (fun _ => 0) f := by
  have hz : Slopes (fun _ => 0) 0 := fun l _ => by simpa using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) l (𝓝 0))
  exact hz.crossing hs hd continuous_const hf (by simpa only [sub_zero] using hm)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : Ω → ℝ → ℝ}

/-- Measurability of both edges without assuming a unique zero. Each half-line
event is determined by a single observation outside a fixed null set. -/
theorem endpoints_aemeasurable (hm : ∀ x, AEMeasurable (fun ω => J ω x) P)
    (hc : ∀ᵐ ω ∂P, Crossing (fun _ => 0) (J ω)) :
    AEMeasurable (fun ω => leftShock (fun _ => 0) (J ω)) P ∧
    AEMeasurable (fun ω => rightShock (fun _ => 0) (J ω)) P := by
  constructor
  · apply NullMeasurable.aemeasurable
    change Measurable (fun ω : NullMeasurableSpace Ω P => leftShock (fun _ => 0) (J ω))
    apply measurable_of_Iic
    intro x
    refine ((hm x).nullMeasurableSet_preimage (measurableSet_Ici (a := 0))).congr ?_
    filter_upwards [hc] with ω hω
    exact propext (hω.left_iff x).symm
  · apply NullMeasurable.aemeasurable
    change Measurable (fun ω : NullMeasurableSpace Ω P => rightShock (fun _ => 0) (J ω))
    apply measurable_of_Ici
    intro x
    refine ((hm x).nullMeasurableSet_preimage (measurableSet_Iic (a := 0))).congr ?_
    filter_upwards [hc] with ω hω
    exact propext (hω.right_iff x).symm

end Shocks
