import Shocks.Exclusion
import StationaryHorizon.Main

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath} {θ : ℝ}


/-- The two limiting slopes in Proposition 4.4, with left slope 2a. -/
def EndSlopes (p : CFP) (a b : ℝ) :=
  Tendsto (fun x => path p x / x) atBot (𝓝 (2*a)) ∧
  Tendsto (fun x => path p x / x) atTop (𝓝 (2*b))

variable {p : CFP} {a b : ℝ}

theorem EndSlopes.toUC (h : EndSlopes p a b) :
    IsUC (fun x => (path p x : EReal)) := by
  refine ⟨(EReal.continuous_coe_iff.mpr (path p).continuous).upperSemicontinuous,
    ?_,⟨0,EReal.bot_lt_coe _⟩⟩
  let B := |2*a|+|2*b|+1
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((h.2.abs.eventually
    (Iio_mem_nhds (show |2*b| < B by unfold B; linarith [abs_nonneg (2*a)]))).and
    (eventually_gt_atTop 0))
  obtain ⟨s,hs⟩ := eventually_atBot.mp ((h.1.abs.eventually
    (Iio_mem_nhds (show |2*a| < B by unfold B; linarith [abs_nonneg (2*b)]))).and
    (eventually_lt_atBot 0))
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := s) (b := r) |>.image (path p).continuous).bddAbove
  refine ⟨|A|+1,B,by positivity,hb,fun x => EReal.coe_le_coe_iff.mpr ?_⟩
  have ht (hx : |path p x / x| < B) (hne : x ≠ 0) : path p x ≤ |A|+1+B*|x| := by
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr hne)] at hx
    linarith [le_abs_self (path p x),abs_nonneg A]
  rcases le_total r x with hx|hx
  · exact ht (hr x hx).1 (hr x hx).2.ne'
  rcases le_total x s with hy|hy
  · exact ht (hs x hy).1 (hs x hy).2.ne
  have hfx : path p x ≤ A := hA (mem_image_of_mem (path p) ⟨hy,hx⟩)
  linarith [le_abs_self A,mul_nonneg hb.le (abs_nonneg x)]

theorem EndSlopes.symmetric (h : EndSlopes p (-b) b) : p ∈ V b := by
  intro l hl
  simp only [mem_insert_iff,mem_singleton_iff] at hl
  rcases hl with rfl|rfl
  · apply h.2.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [abs_of_pos hx]
  · have ht := h.1.neg
    rw [mul_neg,neg_neg] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    rw [abs_of_neg hx,div_neg]

theorem EndSlopes.drift (h : EndSlopes p a b) (hab : a ≤ b)
    (hex : a = -b → b ≤ 0) :
    PrescribedDrift (fun x => (path p x : EReal)) (if a+b < 0 then a else b) := by
  let f := fun x => (path p x : EReal)
  have ht : Tendsto (slopeAt f) atTop (𝓝 ((2*b:ℝ):EReal)) := by
    rw [show slopeAt f = _ from funext (slopeAt_real (path p))]
    exact EReal.tendsto_coe.mpr h.2
  have hb : Tendsto (slopeAt f) atBot (𝓝 ((2*a:ℝ):EReal)) := by
    rw [show slopeAt f = _ from funext (slopeAt_real (path p))]
    exact EReal.tendsto_coe.mpr h.1
  change PrescribedDrift f _
  rw [PrescribedDrift,ht.limsup_eq,hb.liminf_eq]
  split_ifs with hs
  · exact ⟨fun hz => by linarith,fun hp => by linarith,
      fun _ => ⟨hb,EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩
  · refine ⟨fun hz => ?_, fun hp => ⟨ht,EReal.coe_lt_coe_iff.mpr ?_⟩,fun hn => by linarith⟩
    · have ha : a = 0 := by linarith
      simp [ha,hz]
    · by_contra! hn
      exact hp.not_ge (hex (by linarith))

variable {μ : Measure CFP} [IsProbabilityMeasure μ]

set_option maxHeartbeats 700000 in
/-- One-component uniqueness in the basin of a fixed direction. -/
theorem InvariantPinned.brownian (hi : InvariantPinned P μ) (hp : IsDirectedLandscapeLaw P)
    (hμ : ∀ᵐ p ∂μ, IsUC (fun x => (path p x : EReal)) ∧
      PrescribedDrift (fun x => (path p x : EReal)) θ) :
    is_two_sided_brownian_with_drift path μ 2 (2*θ) := by
  obtain ⟨R,G,hR,hg,hc,ha⟩ := cadlag_horizon_exists
  let W := (LandscapeField × CFP) × (ℝ → PinnedPath)
  let S := (P.toMeasure.prod μ).prod R
  let L : W → LandscapeField := fun z => z.1.1
  let Z : W → CFP := fun z => z.1.2
  let H : W → ℝ → PinnedPath := G ∘ Prod.snd
  have hl : HasLaw L P.toMeasure S :=
    (measurePreserving_fst (ν := μ)).hasLaw.comp measurePreserving_fst.hasLaw
  have hz : HasLaw Z μ S :=
    (measurePreserving_snd (μ := P.toMeasure)).hasLaw.comp measurePreserving_fst.hasLaw
  have hv' : ∀ᵐ z ∂S, IsUC (fun x => (path (Z z) x : EReal)) ∧
      PrescribedDrift (fun x => (path (Z z) x : EReal)) θ := by
    rw [← hz.map_eq] at hμ
    exact ae_of_ae_map hz.aemeasurable hμ
  have hH : HorizonLaws S H := by
    intro n d hd
    obtain ⟨ν,hp,hw,h⟩ := ha n d hd
    exact ⟨ν,hp,hw,h.comp measurePreserving_snd.hasLaw⟩
  have hI : IndepFun L H S := indepFun_prod measurable_fst (Measurable.of_eval hg)
  have hG (d : ℝ) : Measurable (fun z => H z d) := (hg d).comp measurable_snd
  have hd (z : W) : IsCadlag (fun d => (H z d).val) := hc _
  have hm : Measurable L := measurable_fst.fst
  have hb := landscape_bound_ae hp hl
  obtain ⟨hc',ht⟩ := landscape_comparison_inputs hp hl hm hG hd hH
    (hI.comp measurable_forward measurable_id) hb
  let F (z : W) (_ : Fin 1) (x : ℝ) := (path (Z z) x : EReal)
  let E (p : CFP) (_ : Fin 1) := path p
  let X (t : ℝ) (z : W) := if ht : 0 < t then
    E (pin (step (continuumLandscapeSlab 0 t ht (L z)) (Z z))) else E (Z z)
  have he : Measurable E := Measurable.of_eval fun _ => continuous_path.measurable
  have hiX (t : ℝ) (ht : 0 < t) : IdentDistrib (X t) (E ∘ Z) S S := by
    simp only [X,dite_eq_left ht]
    exact (((hi t ht).comp measurePreserving_fst.hasLaw).identDistrib hz).comp he
  have hx (t : ℝ) : AEMeasurable (X t) S := by
    by_cases ht : 0 < t
    · exact (hiX t ht).aemeasurable_fst
    · simp only [X,dite_eq_right ht]
      exact he.comp_aemeasurable hz.aemeasurable
  have hu : ∀ᵐ z ∂S, ∀ i, IsUC (F z i) ∧ PrescribedDrift (F z i) θ :=
    hv'.mono fun _ hw _ => hw
  have hd' : IdentDistrib (E ∘ Z) (fun z (_ : Fin 1) => (H z θ).val) S S := by
    refine invariant_path_law (hH.path_convergence (L := landscapeValue ∘ L)
      (d := fun _ => θ) hG hd hc' ht hu hx ?_) hiX
    intro t hpos
    filter_upwards [hb] with z hz' i x
    obtain ⟨C,hC⟩ := hz'
    simp only [X,dite_eq_left hpos,E,pin_apply,step_eq hC hpos]
    rfl
  have heq : IdentDistrib (fun z => (H z θ).val) path S μ :=
    (hd'.symm.comp (measurable_pi_apply (0 : Fin 1))).trans
      ((hz.identDistrib (MeasurePreserving.id μ).hasLaw).comp continuous_path.measurable)
  exact brownian_drift_of_identDistrib (hH.fixed_direction hd θ).2 heq

/-- Corollary 4.5 combined with Proposition 4.8, given the deterministic
ordered slopes supplied by Proposition 4.4. -/
theorem brownian_of_endSlopes (hp : IsDirectedLandscapeLaw P) (hi : InvariantPinned P μ)
    (hab : a ≤ b) (h : ∀ᵐ p ∂μ, EndSlopes p a b) :
    is_two_sided_brownian_with_drift path μ 2 (2*(if a+b < 0 then a else b)) := by
  have hex (he : a = -b) : b ≤ 0 := by
    by_contra! hb
    subst a
    exact exclude_V hp hb (h.mono fun _ hw => hw.symmetric) hi
  exact hi.brownian hp (h.mono fun _ hw => ⟨hw.toUC,hw.drift hab hex⟩)

end Shocks
end
