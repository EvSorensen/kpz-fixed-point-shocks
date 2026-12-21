import Shocks.State

open Set Filter Topology

noncomputable section
namespace Shocks

def pack (f : C(ℝ, ℝ)) (h : Admissible f) : CFP :=
  ⟨(f, fun n => cap f (weight n)),h,fun _ => rfl⟩

def path (p : CFP) : C(ℝ, ℝ) := p.val.1

theorem path_injective : Function.Injective path := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext h
  funext n
  rw [← p.property.2 n, ← q.property.2 n]
  change cap (path p) _ = cap (path q) _
  rw [h]

theorem continuous_path : Continuous path :=
  continuous_fst.comp continuous_subtype_val

theorem path_admissible (p : CFP) : Admissible (path p) := p.property.1

variable {u : ℕ → CFP} {p : CFP}

theorem uniform_bound (h : Tendsto u atTop (𝓝 p)) (a : ℝ) (ha : 0 < a) :
    ∃ B, ∀ i x, path (u i) x - a*x^2 ≤ B := by
  obtain ⟨n,hn⟩ := small_weight ha
  have ht : Tendsto (fun i => (u i).val.2 n) atTop (𝓝 (p.val.2 n)) :=
    tendsto_pi_nhds.mp (((continuous_snd.comp continuous_subtype_val).tendsto p).comp h) n
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  refine ⟨B,fun i x => ?_⟩
  have hu := (path_admissible (u i)).le_cap (weight_pos n) x
  have he : cap (path (u i)) (weight n) = (u i).val.2 n := (u i).property.2 n
  have hi : (u i).val.2 n ≤ B := hB (mem_range_self i)
  linarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg x)]

/-- Lemma C.1. Uniform upper bounds at every positive penalty suffice. -/
theorem tendsto_iff_bounds :
    Tendsto u atTop (𝓝 p) ↔ Tendsto (path ∘ u) atTop (𝓝 (path p)) ∧
      ∀ a : ℝ, 0 < a → ∃ B, ∀ i x, path (u i) x - a*x^2 ≤ B := by
  constructor
  · exact fun h => ⟨(continuous_path.tendsto p).comp h,uniform_bound h⟩
  rintro ⟨hu,hb⟩
  apply tendsto_subtype_rng.mpr
  refine Tendsto.prodMk_nhds hu (tendsto_pi_nhds.mpr (fun n => ?_))
  change Tendsto (fun i => (u i).val.2 n) atTop (𝓝 (p.val.2 n))
  rw [← p.property.2 n]
  exact (cap_tendsto hu (fun i => path_admissible (u i)) (path_admissible p) hb
    (weight_pos n)).congr (fun i => (u i).property.2 n)

/-- The graph topology agrees with the convergence criterion of Section 2.2. -/
theorem tendsto_iff_caps :
    Tendsto u atTop (𝓝 p) ↔ Tendsto (path ∘ u) atTop (𝓝 (path p)) ∧
      ∀ a : ℝ, 0 < a → Tendsto (fun i => cap (path (u i)) a) atTop (𝓝 (cap (path p) a)) := by
  rw [tendsto_iff_bounds]
  refine ⟨fun ⟨hu,hb⟩ => ⟨hu,fun _ ha => cap_tendsto hu
    (fun i => path_admissible (u i)) (path_admissible p) hb ha⟩,?_⟩
  rintro ⟨hu,hc⟩
  refine ⟨hu,fun a ha => ?_⟩
  obtain ⟨B,hB⟩ := (hc a ha).bddAbove_range
  exact ⟨B,fun i x => ((path_admissible (u i)).le_cap ha x).trans (hB (mem_range_self i))⟩

end Shocks
