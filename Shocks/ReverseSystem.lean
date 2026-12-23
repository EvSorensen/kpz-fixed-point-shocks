import StationaryHorizon.Projective

open MeasureTheory ProbabilityTheory PathLaws Set
noncomputable section
namespace Shocks

/-- A deterministic step from time −(n+1) to −n, together with its
compatible one-time laws. -/
structure ReverseSystem (W : Type*) [MeasurableSpace W] where
  law : ℕ → Measure W
  prob : ∀ n, IsProbabilityMeasure (law n)
  step : ℕ → W → W
  preserves : ∀ n, MeasurePreserving (step n) (law (n+1)) (law n)

namespace ReverseSystem

variable {W : Type*} [MeasurableSpace W] (S : ReverseSystem W)

def reach (i : ℕ) : ℕ → W → W
  | 0 => id
  | n+1 => if i ≤ n then reach i n ∘ S.step n else id

theorem reach_self (n : ℕ) : S.reach n n = id := by
  cases n <;> simp [reach]

theorem reach_next {i n : ℕ} (h : i ≤ n) :
    S.reach i (n+1) = S.reach i n ∘ S.step n := by simp [reach,h]

theorem reach_preserves {i n : ℕ} (h : i ≤ n) :
    MeasurePreserving (S.reach i n) (S.law n) (S.law i) := by
  induction n, h using Nat.le_induction with
  | base => rw [reach_self]; exact MeasurePreserving.id _
  | succ n h ih => rw [reach_next S h]; exact ih.comp (S.preserves n)

theorem reach_comp {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    S.reach i j ∘ S.reach j n = S.reach i n := by
  induction n, hjn using Nat.le_induction with
  | base => rw [reach_self, Function.comp_id]
  | succ n h ih =>
    rw [reach_next S h,reach_next S (hij.trans h),← Function.comp_assoc,ih]

def sample (I : Finset ℕ) (w : W) (i : I) := S.reach i.val (I.sup id) w

theorem measurable_sample (I : Finset ℕ) : Measurable (S.sample I) :=
  Measurable.of_eval fun i => (S.reach_preserves
    (show i.val ≤ I.sup id from Finset.le_sup (f := id) i.property)).measurable

def marginal (I : Finset ℕ) := (S.law (I.sup id)).map (S.sample I)

instance (I : Finset ℕ) : IsProbabilityMeasure (S.marginal I) :=
  (Measure.isProbabilityMeasure_map_iff (S.measurable_sample I).aemeasurable).mpr (S.prob _)

theorem projective : IsProjectiveMeasureFamily (α := fun _ : ℕ => W) S.marginal := by
  intro I J hj
  have hl : J.sup id ≤ I.sup id := Finset.sup_mono hj
  have he : Finset.restrict₂ (π := fun _ : ℕ => W) hj ∘ S.sample I =
      S.sample J ∘ S.reach (J.sup id) (I.sup id) := by
    funext w j
    exact congrFun (S.reach_comp (show j.val ≤ J.sup id from
      Finset.le_sup (f := id) j.property) hl).symm w
  have hm : Measurable (Finset.restrict₂ (π := fun _ : ℕ => W) hj) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold marginal
  rw [Measure.map_map hm (S.measurable_sample I),he,
    ← Measure.map_map (S.measurable_sample J) (S.reach_preserves hl).measurable,
    (S.reach_preserves hl).map_eq]

variable {Q : Measure (ℕ → W)}

theorem sampled (h : IsProjectiveLimit (α := fun _ : ℕ => W) Q S.marginal) (I : Finset ℕ) :
    MeasurePreserving (fun f : ℕ → W => fun i : I => f i.val) Q (S.marginal I) :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _, h I⟩

theorem coordinate (h : IsProjectiveLimit (α := fun _ : ℕ => W) Q S.marginal) (i : ℕ) :
    MeasurePreserving (fun f : ℕ → W => f i) Q (S.law i) := by
  let I : Finset ℕ := {i}
  let j : I := ⟨i,Finset.mem_singleton_self _⟩
  have he : MeasurePreserving (fun v : I → W => v j) (S.marginal I) (S.law i) := by
    refine ⟨measurable_pi_apply _,?_⟩
    rw [marginal,Measure.map_map (measurable_pi_apply j) (S.measurable_sample I)]
    exact (S.reach_preserves (show i ≤ I.sup id from Finset.le_sup (f := id) j.property)).map_eq
  exact he.comp (S.sampled h I)

theorem step_ae [StandardBorelSpace W]
    (h : IsProjectiveLimit (α := fun _ : ℕ => W) Q S.marginal) (n : ℕ) :
    ∀ᵐ f ∂Q, S.step n (f (n+1)) = f n := by
  let I : Finset ℕ := {n,n+1}
  let i : I := ⟨n,by simp [I]⟩
  let j : I := ⟨n+1,by simp [I]⟩
  have hm : MeasurableSet {v : I → W | S.step n (v j) = v i} :=
    measurableSet_eq_fun ((S.preserves n).measurable.comp (measurable_pi_apply _))
      (measurable_pi_apply _)
  have hh : ∀ᵐ v ∂S.marginal I, S.step n (v j) = v i := by
    refine (ae_map_iff (S.measurable_sample I).aemeasurable hm).mpr (.of_forall fun w => ?_)
    have hle : n+1 ≤ I.sup id := Finset.le_sup (f := id) j.property
    have he := S.reach_comp (Nat.le_succ n) hle
    rw [reach_next S le_rfl,reach_self,Function.id_comp] at he
    exact congrFun he w
  exact (S.sampled h I).quasiMeasurePreserving.ae hh

theorem exists_process [StandardBorelSpace W] :
    ∃ Q : Measure (ℕ → W), IsProbabilityMeasure Q ∧
      (∀ n, MeasurePreserving (fun f => f n) Q (S.law n)) ∧
      (∀ᵐ f ∂Q, ∀ n, S.step n (f (n+1)) = f n) := by
  obtain ⟨Q,⟨hQ,h⟩,_⟩ := existsUnique_projective_limit_probability_measure
    ℕ (fun _ => W) S.marginal S.projective
  exact ⟨Q,hQ,S.coordinate h,ae_all_iff.mpr (S.step_ae h)⟩

end ReverseSystem
end Shocks
end
