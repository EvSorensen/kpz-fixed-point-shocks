import Shocks.Cutoff
import Shocks.PairObservation

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

theorem same_sup {f g : C(ℝ,ℝ)} {T : Sheet} {a R : ℝ}
    (ha : 0 < a) (hr : 0 < R) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hf : ∀ x, f x - a*x^2 ≤ R) (hg : ∀ x, g x - a*x^2 ≤ R)
    (ht : ∀ x, T (x,0) - T (0,0) + 2*a*x^2 ≤ R)
    (he : ∀ x ∈ Icc (-(1+2*R/a)) (1+2*R/a), f x = g x) :
    sSup (range fun x => f x + T (x,0)) = sSup (range fun x => g x + T (x,0)) := by
  let K := Icc (-(1+2*R/a)) (1+2*R/a)
  have h0 : (0:ℝ) ∈ K := abs_le.mp (by rw [abs_zero]; positivity)
  have hex (p : C(ℝ,ℝ)) (hp : ∀ x, p x - a*x^2 ≤ R) (hz : p 0 = 0) :
      ∃ z, nearMax p (fun x => T (x,0)) z := by
    have hc : Continuous (fun x => p x + T (x,0)) :=
      p.continuous.add (T.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨z,hz',hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hc.continuousOn
    refine ⟨z,fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact hmax hx
    · refine le_trans ?_ (show p 0 + T (0,0) ≤ _ from hmax h0)
      have hh : 1+2*R/a < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      have h₁ : 1 < |x| := by linarith [show 0 < 2*R/a by positivity]
      have h₂ : |x| ≤ x^2 := by nlinarith [sq_abs x]
      have h₃ := (div_lt_iff₀ ha).mp (show 2*R/a < x^2 by linarith)
      linarith [hp x,ht x]
  obtain ⟨x,hx⟩ := hex f hf hf₀
  obtain ⟨y,hy⟩ := hex g hg hg₀
  have hval (p : C(ℝ,ℝ)) (z : ℝ) (hz : nearMax p (fun x => T (x,0)) z) :
      sSup (range fun x => p x + T (x,0)) = p z + T (z,0) :=
    IsGreatest.csSup_eq ⟨mem_range_self _, by rintro _ ⟨w,rfl⟩; exact hz w⟩
  rw [hval f x hx,hval g y hy]
  exact same_value (T := fun x => T (x,0)) ha hr (by simpa only [hf₀,sub_zero] using hf)
    (by simpa only [hg₀,sub_zero] using hg) ht he hx hy

def pairCaps (a R : ℝ) (p : InitialPair) :=
  ∀ x, p.1 x - a*x^2 ≤ R ∧ p.2 x - a*x^2 ≤ R

def pairMatch (R : ℝ) (p q : InitialPair) :=
  ∀ x ∈ Icc (-R) R, p.1 x = q.1 x ∧ p.2 x = q.2 x

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

theorem compare_increment {A B : ℕ → Ω → InitialPair} {T : ℕ → Ω → Sheet}
    (h₀ : ∀ n, ∀ᵐ ω ∂Q, (A n ω).1 0 = 0 ∧ (A n ω).2 0 = 0 ∧
      (B n ω).1 0 = 0 ∧ (B n ω).2 0 = 0)
    (hA : ∀ a : ℝ, 0 < a → Controlled Q (fun R n ω => pairCaps a R (A n ω)))
    (hB : ∀ a : ℝ, 0 < a → Controlled Q (fun R n ω => pairCaps a R (B n ω)))
    (hT : ∃ a : ℝ, 0 < a ∧ Controlled Q (fun R n ω =>
      ∀ z : ℝ, T n ω (z,0) - T n ω (0,0) + 2*a*z^2 ≤ R))
    (he : ∀ R : ℝ, 0 < R → Tendsto (fun n => Q {ω | pairMatch R (A n ω) (B n ω)})
      atTop (𝓝 1)) :
    Tendsto (fun n => Q {ω | rawGap (T n ω,A n ω) 0 = rawGap (T n ω,B n ω) 0})
      atTop (𝓝 1) := by
  obtain ⟨a,ha,hT⟩ := hT
  have hab : Controlled Q (fun R n ω => pairCaps a R (A n ω) ∧ pairCaps a R (B n ω)) := by
    refine (hA a ha).combine (hB a ha) fun R S hr hs =>
      ⟨max R S,lt_max_of_lt_left hr,fun n => .of_forall fun ω h k => ?_⟩
    exact ⟨fun x => ⟨(h x).1.trans (le_max_left _ _),(h x).2.trans (le_max_left _ _)⟩,
      fun x => ⟨(k x).1.trans (le_max_right _ _),(k x).2.trans (le_max_right _ _)⟩⟩
  have hall : Controlled Q (fun R n ω =>
      pairCaps a R (A n ω) ∧ pairCaps a R (B n ω) ∧
      ∀ z, T n ω (z,0) - T n ω (0,0) + 2*a*z^2 ≤ R) := by
    refine hab.combine hT fun R S hr hs =>
      ⟨max R S,lt_max_of_lt_left hr,fun n => .of_forall fun ω h k => ?_⟩
    exact ⟨fun x => ⟨(h.1 x).1.trans (le_max_left _ _),(h.1 x).2.trans (le_max_left _ _)⟩,
      fun x => ⟨(h.2 x).1.trans (le_max_left _ _),(h.2 x).2.trans (le_max_left _ _)⟩,
      fun z => (k z).trans (le_max_right _ _)⟩
  refine probability_match (H := fun R n => {ω | pairMatch (1+2*R/a) (A n ω) (B n ω)})
    hall (fun R hr => he _ (by positivity)) (fun R hr n => ?_)
  filter_upwards [h₀ n] with ω hω
  rintro ⟨h₁,h₂,h₃⟩ hx
  exact congrArg₂ (· - ·)
    (same_sup ha hr hω.2.1 hω.2.2.2 (fun x => (h₁ x).2) (fun x => (h₂ x).2)
      h₃ (fun x h => (hx x h).2))
    (same_sup ha hr hω.1 hω.2.2.1 (fun x => (h₁ x).1) (fun x => (h₂ x).1)
      h₃ (fun x h => (hx x h).1))

end Shocks
end
