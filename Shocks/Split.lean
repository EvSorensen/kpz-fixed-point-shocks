import Shocks.Borel

open MeasureTheory Set Filter Topology StationaryHorizon

noncomputable section
namespace Shocks

def joinProfiles (p : CFP × CFP) : CFP :=
  pack ⟨fun x => max (path p.1 x) (path p.2 x),
    (path p.1).continuous.max (path p.2).continuous⟩ (by
    intro a ha
    obtain ⟨A,hA⟩ := path_admissible p.1 a ha
    obtain ⟨B,hB⟩ := path_admissible p.2 a ha
    refine ⟨max A B,fun x => ?_⟩
    change max (path p.1 x) (path p.2 x) - _ ≤ _
    rw [← max_sub_sub_right]
    exact max_le_max (hA x) (hB x))

theorem joinProfiles_apply (p q : CFP) (x : ℝ) :
    path (joinProfiles (p,q)) x = max (path p x) (path q x) := rfl

theorem continuous_joinProfiles : Continuous joinProfiles := by
  have hc : Continuous (path ∘ joinProfiles) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_eval.comp ((continuous_path.comp
      (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).max
      (continuous_eval.comp ((continuous_path.comp
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  refine tendsto_iff_bounds.mpr ⟨(hc.tendsto p).comp hu,fun a ha => ?_⟩
  obtain ⟨A,hA⟩ := uniform_bound ((continuous_fst.tendsto p).comp hu) a ha
  obtain ⟨B,hB⟩ := uniform_bound ((continuous_snd.tendsto p).comp hu) a ha
  refine ⟨max A B,fun i x => ?_⟩
  change max (path (u i).1 x) (path (u i).2 x) - _ ≤ _
  rw [← max_sub_sub_right]
  exact max_le_max (hA i x) (hB i x)

def trim (d : ℝ) (p : CFP) : CFP :=
  pack ⟨fun x => path p x - max (d*x) 0,by fun_prop⟩ (by
    intro a ha
    obtain ⟨A,hA⟩ := path_admissible p a ha
    refine ⟨A,fun x => ?_⟩
    change path p x - max (d*x) 0 - _ ≤ _
    linarith [hA x,le_max_right (d*x) 0])

theorem trim_apply (d : ℝ) (p : CFP) (x : ℝ) :
    path (trim d p) x = path p x - max (d*x) 0 := rfl

theorem continuous_trim (d : ℝ) : Continuous (trim d) := by
  let h : C(ℝ,ℝ) := ⟨fun x => max (d*x) 0,by fun_prop⟩
  have hc : Continuous (path ∘ trim d) := continuous_path.sub (continuous_const (y := h))
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  refine tendsto_iff_bounds.mpr ⟨(hc.tendsto p).comp hu,fun a ha => ?_⟩
  obtain ⟨A,hA⟩ := uniform_bound hu a ha
  refine ⟨A,fun i x => ?_⟩
  change path (u i) x - max (d*x) 0 - _ ≤ _
  linarith [hA i x,le_max_right (d*x) 0]

/-- A fixed split at zero avoids any measurable choice of a minimizer.
Each branch coincides with the input on one half-line. -/
def splitV (θ : ℝ) (p : CFP) := (trim (4*θ) p,trim (-(4*θ)) p)

theorem continuous_splitV (θ : ℝ) : Continuous (splitV θ) :=
  (continuous_trim _).prodMk (continuous_trim _)

theorem join_splitV (θ : ℝ) (p : CFP) : joinProfiles (splitV θ p) = p := by
  apply path_injective
  ext x
  rw [splitV,joinProfiles_apply,trim_apply,trim_apply,neg_mul]
  rcases le_total (4*θ*x) 0 with h|h
  · rw [max_eq_right h,sub_zero]
    exact max_eq_left (sub_le_self _ (le_max_right _ _))
  · rw [max_eq_right (neg_nonpos.mpr h),sub_zero]
    exact max_eq_right (sub_le_self _ (le_max_right _ _))

theorem splitV_mem {θ : ℝ} (hθ : 0 < θ) {p : CFP} (hp : p ∈ V θ) :
    splitV θ p ∈ Y θ := by
  have hpos : 0 < 4*θ := by positivity
  have ht := hp atTop (by simp)
  have hb := hp atBot (by simp)
  have ha := ht.sub_const (4*θ)
  have hc := hb.neg.add_const (4*θ)
  rw [show 2*θ - 4*θ = -(2*θ) by ring] at ha
  rw [show -(2*θ) + 4*θ = 2*θ by ring] at hc
  constructor
  · intro l hl
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · apply ha.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      change path p x / |x| - 4*θ = path (trim (4*θ) p) x / x
      rw [abs_of_pos hx,trim_apply,max_eq_left (mul_pos hpos hx).le,sub_div,
        mul_div_cancel_right₀ _ hx.ne']
    · apply hb.neg.congr'
      filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
      change -(path p x / |x|) = path (trim (4*θ) p) x / x
      rw [abs_of_neg hx,div_neg,neg_neg,trim_apply,
        max_eq_right (mul_neg_of_pos_of_neg hpos hx).le,sub_zero]
  · intro l hl
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · apply ht.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      change path p x / |x| = path (trim (-(4*θ)) p) x / x
      rw [abs_of_pos hx,trim_apply,neg_mul,max_eq_right (neg_nonpos.mpr (mul_pos hpos hx).le),
        sub_zero]
    · apply hc.congr'
      filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
      change -(path p x / |x|) + 4*θ = path (trim (-(4*θ)) p) x / x
      rw [abs_of_neg hx,div_neg,neg_neg,trim_apply,neg_mul,
        max_eq_left (neg_nonneg.mpr (mul_neg_of_pos_of_neg hpos hx).le),sub_neg_eq_add,
        add_div,mul_div_cancel_right₀ _ hx.ne]

theorem lemma_4_7 {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : ↥(V θ) → ↥(Y θ), Continuous A ∧ Measurable A ∧
      ∀ f, joinProfiles (A f).val = f.val := by
  let A (f : ↥(V θ)) : ↥(Y θ) := ⟨splitV θ f.val,splitV_mem hθ f.property⟩
  have hc : Continuous A :=
    ((continuous_splitV θ).comp continuous_subtype_val).subtype_mk _
  exact ⟨A,hc,hc.measurable,fun f => join_splitV θ f.val⟩

theorem lemma_2_6 {L : Field} {C s t : ℝ} (hb : GlobalParabolicBound L C)
    (hc : SliceContinuous L s) (ht : s < t) (p q : CFP) :
    evolveProfile hb hc ht (joinProfiles (p,q)) =
      joinProfiles (evolveProfile hb hc ht p,evolveProfile hb hc ht q) := by
  apply path_injective
  ext x
  exact flow_max (flow_regular hb hc ht p).2 (flow_regular hb hc ht q).2 x

theorem splitV_evolution {L : Field} {C s t : ℝ} (hb : GlobalParabolicBound L C)
    (hc : SliceContinuous L s) (ht : s < t) (θ : ℝ) (p : CFP) :
    evolveProfile hb hc ht p = joinProfiles
      (evolveProfile hb hc ht (splitV θ p).1,evolveProfile hb hc ht (splitV θ p).2) := by
  simpa only [Prod.mk.eta,join_splitV] using
    lemma_2_6 hb hc ht (splitV θ p).1 (splitV θ p).2

end Shocks
end
