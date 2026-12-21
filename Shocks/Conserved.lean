import Shocks.Extremal
import Mathlib.Probability.ConditionalProbability

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {P : ProbabilityMeasure LandscapeField} {μ : Measure CFP} [IsProbabilityMeasure μ]

def pinnedAt (t : ℝ) (ht : 0 < t) (z : LandscapeField × CFP) :=
  pin (step (continuumLandscapeSlab 0 t ht z.1) z.2)

theorem measurable_pinnedAt (t : ℝ) (ht : 0 < t) : Measurable (pinnedAt t ht) := by
  have h := measurable_step.comp (((measurable_slab ht).comp
    (show Measurable (fun z : LandscapeField × CFP => z.1) from measurable_fst)).prodMk
      measurable_snd)
  exact continuous_pin.measurable.comp h

def Conserved (P : ProbabilityMeasure LandscapeField) (μ : Measure CFP) (A : Set CFP) :=
  ∀ t : ℝ, ∀ ht : 0 < t, ∀ᵐ z ∂P.toMeasure.prod μ, pinnedAt t ht z ∈ A ↔ z.2 ∈ A

theorem InvariantPinned.conditional (hi : InvariantPinned P μ) {A : Set CFP}
    (ha : MeasurableSet A) (hc : Conserved P μ A) :
    InvariantPinned P (cond μ A) := by
  intro t ht
  have hm := measurable_pinnedAt t ht
  have he : (P.toMeasure.prod μ).map (pinnedAt t ht) = μ := (hi t ht).map_eq
  refine ⟨hm.aemeasurable,?_⟩
  have hr : P.toMeasure.prod (μ.restrict A) =
      (P.toMeasure.prod μ).restrict (univ ×ˢ A) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hx : (univ ×ˢ A : Set (LandscapeField × CFP)) =ᵐ[P.toMeasure.prod μ]
      pinnedAt t ht ⁻¹' A := by
    filter_upwards [hc t ht] with z hz
    exact propext (by simp only [mem_prod,mem_univ,true_and,mem_preimage,hz])
  change (P.toMeasure.prod (cond μ A)).map (pinnedAt t ht) = cond μ A
  rw [ProbabilityTheory.cond,Measure.prod_smul_right,Measure.map_smul,hr,Measure.restrict_congr_set hx,
    ← Measure.restrict_map hm ha,he]
  exact hm.aemeasurable

theorem ExtremalPinned.zero_one (h : ExtremalPinned P μ) {A : Set CFP}
    (ha : MeasurableSet A) (hc : Conserved P μ A) : μ A = 0 ∨ μ Aᶜ = 0 := by
  by_cases hA : μ A = 0
  · exact Or.inl hA
  right
  by_contra hn
  have hcc : Conserved P μ Aᶜ := fun t ht => (hc t ht).mono fun _ hz => not_congr hz
  let ν : ProbabilityMeasure CFP := ⟨cond μ A,cond_isProbabilityMeasure hA⟩
  let ρ : ProbabilityMeasure CFP := ⟨cond μ Aᶜ,cond_isProbabilityMeasure hn⟩
  have he : μ = μ A • ν.toMeasure + μ Aᶜ • ρ.toMeasure := by
    ext B hB
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_comm (μ A),mul_comm (μ Aᶜ)]
    exact (cond_add_cond_compl_eq (t := B) ha μ).symm
  have hh := h.2 ν ρ (h.1.conditional ha hc) (h.1.conditional ha.compl hcc)
    _ _ (pos_of_ne_zero hA) (pos_of_ne_zero hn) (by rw [measure_add_measure_compl ha,measure_univ]) he
  apply hn
  rw [← hh.1]
  exact ae_cond_mem ha

theorem EndSlopes.evolve {p : CFP} {a b : ℝ} (h : EndSlopes p a b)
    {g : LandscapeField} {C t : ℝ} (hb : GlobalParabolicBound (landscapeValue g) C)
    (ht : 0 < t) : EndSlopes (pinnedAt t ht (g,p)) a b := by
  let F := flow (landscapeValue g) 0 t (path p)
  have he (l : Filter ℝ) (hl : l ∈ ({atTop,atBot} : Set (Filter ℝ)))
      {d : ℝ} (hd : Tendsto (fun x => path p x / x) l (𝓝 d)) :
      Tendsto (fun x => (F x - F 0) / x) l (𝓝 d) := by
    have hh := (hb.slope_limits h.toUC (landscape_slice_continuous g 0) ht l hl).2.2 (d : EReal)
    change Tendsto (slopeAt (fun x => (path p x : EReal))) l (𝓝 (d : EReal)) →
      Tendsto (slopeAt (fun x => (F x : EReal))) l (𝓝 (d : EReal)) at hh
    rw [show slopeAt (fun x => (path p x : EReal)) = _ from funext (slopeAt_real (path p)),
      show slopeAt (fun x => (F x : EReal)) = _ from funext (slopeAt_real F)] at hh
    have hc : Tendsto (fun x : ℝ => F 0 / x) l (𝓝 0) := by
      simp only [mem_insert_iff,mem_singleton_iff] at hl
      simp only [div_eq_mul_inv]
      rcases hl with rfl|rfl
      · simpa using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).const_mul (F 0)
      · simpa using (tendsto_inv_atBot_zero : Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 0)).const_mul (F 0)
    simp_rw [sub_div]
    simpa only [sub_zero] using (EReal.tendsto_coe.mp (hh (EReal.tendsto_coe.mpr hd))).sub hc
  simp only [EndSlopes,pinnedAt,pin_apply,step_eq hb ht]
  exact ⟨he atBot (by simp) h.1,he atTop (by simp) h.2⟩

def belowSlope (u : ℕ → ℝ) (q : ℚ) : Set CFP :=
  {p | ∃ r : ℚ, r < q ∧ ∀ᶠ n in atTop, path p (u n) / u n < r}

theorem measurableSet_belowSlope (u : ℕ → ℝ) (q : ℚ) : MeasurableSet (belowSlope u q) := by
  have he : belowSlope u q = ⋃ r : ℚ, ⋃ (_ : r < q), ⋃ k : ℕ, ⋂ n ≥ k,
      {p : CFP | path p (u n) / u n < r} := by
    ext p
    simp [belowSlope,eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (((continuous_eval_const _).comp continuous_path).measurable.div_const _)
        measurable_const

theorem belowSlope_iff {u : ℕ → ℝ} {p : CFP} {d : ℝ}
    (h : Tendsto (fun n => path p (u n) / u n) atTop (𝓝 d)) (q : ℚ) :
    p ∈ belowSlope u q ↔ d < q := by
  constructor
  · rintro ⟨r,hr,he⟩
    exact (le_of_tendsto h (he.mono fun _ hw => hw.le)).trans_lt (by exact_mod_cast hr)
  · intro hx
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hx
    exact ⟨r,by exact_mod_cast hr',h.eventually (Iio_mem_nhds hr)⟩

/-- Every conserved rational cut has a fixed truth value under an extremal law. -/
theorem ExtremalPinned.fixed_cuts (h : ExtremalPinned P μ) (u : ℕ → ℝ)
    (hc : ∀ q, Conserved P μ (belowSlope u q)) :
    ∀ᵐ p ∂μ, ∀ q, p ∈ belowSlope u q ↔ μ (belowSlope u q) ≠ 0 := by
  refine ae_all_iff.mpr (fun q => ?_)
  by_cases hz : μ (belowSlope u q) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
    simp [hp,hz]
  have he : ∀ᵐ p ∂μ, p ∈ belowSlope u q :=
    (h.zero_one (measurableSet_belowSlope u q) (hc q)).resolve_left hz
  filter_upwards [he] with p hp
  simp [hp,hz]

theorem eq_of_cuts {a b : ℝ} (h : ∀ q : ℚ, a < q ↔ b < q) : a = b := by
  rcases lt_trichotomy a b with hl|he|hg
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
    exact False.elim (hq'.not_ge ((h q).mp hq).le)
  · exact he
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hg
    exact False.elim (hq'.not_ge ((h q).mpr hq).le)

def HasOrderedEnds (μ : Measure CFP) :=
  ∀ᵐ p ∂μ, ∃ a b, a ≤ b ∧ EndSlopes p a b

theorem conserved_cut (hp : IsDirectedLandscapeLaw P) (h : HasOrderedEnds μ)
    {u : ℕ → ℝ} {d : ℝ → ℝ → ℝ}
    (hu : ∀ p a b, EndSlopes p a b →
      Tendsto (fun n => path p (u n) / u n) atTop (𝓝 (d a b))) (q : ℚ) :
    Conserved P μ (belowSlope u q) := by
  intro t ht
  obtain ⟨C,_,hb⟩ := landscape_parabolic_bound hp
  have hl : HasLaw Prod.fst P.toMeasure (P.toMeasure.prod μ) := measurePreserving_fst.hasLaw
  have hz : HasLaw Prod.snd μ (P.toMeasure.prod μ) := measurePreserving_snd.hasLaw
  unfold HasOrderedEnds at h
  rw [← hl.map_eq] at hb
  rw [← hz.map_eq] at h
  filter_upwards [ae_of_ae_map hl.aemeasurable hb,ae_of_ae_map hz.aemeasurable h] with z hw hx
  obtain ⟨a,b,_,he⟩ := hx
  exact (belowSlope_iff (hu _ a b (he.evolve hw ht)) q).trans
    (belowSlope_iff (hu _ a b he) q).symm

theorem deterministic_ends (hp : IsDirectedLandscapeLaw P) (h : ExtremalPinned P μ)
    (he : HasOrderedEnds μ) : ∃ a b, a ≤ b ∧ ∀ᵐ p ∂μ, EndSlopes p a b := by
  let u := fun n : ℕ => -(n:ℝ)
  let v := fun n : ℕ => (n:ℝ)
  have hu (p a b) (hs : EndSlopes p a b) :
      Tendsto (fun n => path p (u n) / u n) atTop (𝓝 (2*a)) :=
    hs.1.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hv (p a b) (hs : EndSlopes p a b) :
      Tendsto (fun n => path p (v n) / v n) atTop (𝓝 (2*b)) :=
    hs.2.comp tendsto_natCast_atTop_atTop
  have h₁ := h.fixed_cuts u (conserved_cut hp he (d := fun a _ => 2*a) hu)
  have h₂ := h.fixed_cuts v (conserved_cut hp he (d := fun _ b => 2*b) hv)
  unfold HasOrderedEnds at he
  obtain ⟨p,⟨a,b,hab,hp'⟩,ha,hb⟩ := (he.and (h₁.and h₂)).exists
  refine ⟨a,b,hab,?_⟩
  filter_upwards [he,h₁,h₂] with z hz h₃ h₄
  obtain ⟨c,d,_,hs⟩ := hz
  have hac : 2*a = 2*c := eq_of_cuts fun q =>
    ((belowSlope_iff (hu _ _ _ hp') q).symm.trans (ha q)).trans
      ((h₃ q).symm.trans (belowSlope_iff (hu _ _ _ hs) q))
  have hbd : 2*b = 2*d := eq_of_cuts fun q =>
    ((belowSlope_iff (hv _ _ _ hp') q).symm.trans (hb q)).trans
      ((h₄ q).symm.trans (belowSlope_iff (hv _ _ _ hs) q))
  rwa [show a = c by linarith,show b = d by linarith]

theorem classification_of_ordered_ends (hp : IsDirectedLandscapeLaw P)
    (he : InvariantPinned P μ → HasOrderedEnds μ) :
    ExtremalPinned P μ ↔ ∃ d, BrownianLaw μ d :=
  classification_of_fixed_slopes hp fun h => deterministic_ends hp h (he h.1)

end Shocks
end
