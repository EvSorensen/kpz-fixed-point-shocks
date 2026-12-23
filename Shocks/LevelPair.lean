import Shocks.ShockFrame

/-! Inverse gap levels and the marks carried by the stationary pair.
A level is assigned to its rightmost crossing, including on plateaux. -/

open MeasureTheory Set Filter Topology StationaryHorizon
noncomputable section
namespace Shocks

def gapAt (z : InitialPair) (x : ℝ) := z.2 x - z.1 x

def viewAt (c : ℝ) (f : C(ℝ,ℝ)) : C(ℝ,ℝ) := ⟨recenter c f, by unfold recenter; fun_prop⟩

def pairAt (c : ℝ) (z : InitialPair) : InitialPair := (viewAt c z.1,viewAt c z.2)

def levelPoint (z : InitialPair) (a : ℝ) := readRight (fun x => gapAt z x - a)

def levelPair (z : InitialPair) (a : ℝ) := pairAt (levelPoint z a) z

theorem continuous_viewAt : Continuous (fun w : ℝ × C(ℝ,ℝ) => viewAt w.1 w.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × C(ℝ,ℝ)) × ℝ => p.1.2 (p.1.1+p.2) - p.1.2 p.1.1)
  fun_prop

theorem continuous_pairAt : Continuous (fun w : ℝ × InitialPair => pairAt w.1 w.2) :=
  (continuous_viewAt.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_viewAt.comp (continuous_fst.prodMk continuous_snd.snd))

theorem measurable_levelPoint : Measurable (fun w : InitialPair × ℝ => levelPoint w.1 w.2) := by
  unfold levelPoint readRight
  refine (cut_embedding.measurable_invFun.comp (Measurable.of_eval fun r =>
    Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const)).neg
  unfold gapAt
  fun_prop

theorem measurable_levelPair : Measurable (fun w : InitialPair × ℝ => levelPair w.1 w.2) :=
  continuous_pairAt.measurable.comp (measurable_levelPoint.prodMk measurable_fst)

theorem gapAt_pairAt (z : InitialPair) (c x : ℝ) :
    gapAt (pairAt c z) x = gapAt z (c+x) - gapAt z c := by
  simp only [gapAt,pairAt,viewAt,ContinuousMap.coe_mk,recenter]
  ring

theorem pairAt_add (z : InitialPair) (c x : ℝ) :
    pairAt x (pairAt c z) = pairAt (c+x) z := by
  apply Prod.ext <;> ext t <;>
    simp [pairAt,viewAt,recenter,add_assoc]

structure ProperGap (z : InitialPair) : Prop where
  mono : Monotone (gapAt z)
  low : Tendsto (gapAt z) atBot atBot
  high : Tendsto (gapAt z) atTop atTop

variable {z : InitialPair}

theorem ProperGap.cross (h : ProperGap z) (a : ℝ) :
    Crossing (fun _ => 0) (fun x => gapAt z x - a) := by
  obtain ⟨x,hx⟩ := (h.low.eventually (eventually_lt_atBot a)).exists
  obtain ⟨y,hy⟩ := (h.high.eventually (eventually_gt_atTop a)).exists
  exact crossing_of_tails continuous_const (by unfold gapAt; fun_prop)
    (by intro x y hxy; simp only [sub_zero]; exact sub_le_sub (h.mono hxy) le_rfl)
    ⟨x,sub_neg.mpr hx⟩ ⟨y,sub_pos.mpr hy⟩

theorem ProperGap.point_iff (h : ProperGap z) (a x : ℝ) :
    x ≤ levelPoint z a ↔ gapAt z x ≤ a := by
  rw [levelPoint,(recover_edges (h.cross a)).2,(h.cross a).right_iff,sub_nonpos]

theorem ProperGap.at_level (h : ProperGap z) (a : ℝ) :
    gapAt z (levelPoint z a) = a := by
  rw [levelPoint,(recover_edges (h.cross a)).2]
  exact sub_eq_zero.mp (Eq.symm (h.cross a).right.1)

theorem ProperGap.shift (h : ProperGap z) (c : ℝ) : ProperGap (pairAt c z) := by
  constructor
  · intro x y he
    rw [gapAt_pairAt,gapAt_pairAt]
    exact sub_le_sub (h.mono (by linarith : c+x ≤ c+y)) le_rfl
  · apply tendsto_atBot.2
    intro b
    obtain ⟨d,hd⟩ := eventually_atBot.mp (h.low.eventually (eventually_le_atBot (b+gapAt z c)))
    filter_upwards [eventually_le_atBot (d-c)] with x hx
    rw [gapAt_pairAt,sub_le_iff_le_add]
    exact hd _ (by linarith)
  · apply tendsto_atTop.2
    intro b
    obtain ⟨d,hd⟩ := eventually_atTop.mp (h.high.eventually (eventually_ge_atTop (b+gapAt z c)))
    filter_upwards [eventually_ge_atTop (d-c)] with x hx
    rw [gapAt_pairAt,le_sub_iff_add_le]
    exact hd _ (by linarith)

theorem ProperGap.levelPoint_shift (h : ProperGap z) (c a : ℝ) :
    levelPoint (pairAt c z) (a-gapAt z c) = levelPoint z a - c := by
  apply eq_of_forall_le_iff
  intro x
  rw [(h.shift c).point_iff,gapAt_pairAt,sub_le_sub_iff_right,le_sub_iff_add_le,
    add_comm x c,h.point_iff]

theorem ProperGap.levelPair_shift (h : ProperGap z) (c a : ℝ) :
    levelPair (pairAt c z) (a-gapAt z c) = levelPair z a := by
  rw [levelPair,levelPair,h.levelPoint_shift,pairAt_add,show c+(levelPoint z a-c) = levelPoint z a by ring]

theorem ProperGap.strict_ae (h : ProperGap z) :
    ∀ᵐ a ∂(volume : Measure ℝ), levelPair z a ∈ strictFrame := by
  have ht := (countable_ties (f := z.1) (g := z.2) h.mono).measure_zero (volume : Measure ℝ)
  have hn : ∀ᵐ a ∂(volume : Measure ℝ), ¬ ∃ x y : ℝ, x < y ∧
      z.1 x + a = z.2 x ∧ z.1 y + a = z.2 y := by
    rw [ae_iff]
    simpa only [not_not] using ht
  filter_upwards [hn] with a ha
  let b := levelPoint z a
  have hg : gapAt z b = a := h.at_level a
  refine ⟨by simp [levelPair,pairAt,viewAt,recenter],fun r hr => ?_⟩
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hr' : a < gapAt z (b+r) := lt_of_not_ge fun he =>
    (show b < b+r by linarith).not_ge ((h.point_iff a _).mpr he)
  have hl : gapAt z (b+ -(r:ℝ)) < a := by
    refine lt_of_le_of_ne ((h.point_iff a _).mp (by unfold b; linarith)) ?_
    intro he
    apply ha
    exact ⟨b+ -(r:ℝ),b,by linarith,by unfold gapAt at he; linarith,
      by unfold gapAt at hg; linarith⟩
  refine ⟨sub_pos.mp ?_,sub_neg.mp ?_⟩
  · change 0 < gapAt (pairAt b z) r
    rw [gapAt_pairAt,hg]
    exact sub_pos.mpr hr'
  · change gapAt (pairAt b z) (-(r:ℝ)) < 0
    rw [gapAt_pairAt,hg]
    exact sub_neg.mpr hl

end Shocks
end
