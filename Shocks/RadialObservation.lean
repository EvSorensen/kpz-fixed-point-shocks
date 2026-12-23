import Shocks.BrownianInputs
import Shocks.Split
import Shocks.Transition
import Shocks.NuFluctuations

/-! The position of a shock from a pinned profile with two outgoing slopes
is a measurable function of that profile and the forward slab. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

open Real

def radialPath (θ : ℝ) (B : FourPaths) : C(ℝ,ℝ) :=
  ⟨radialData B θ,by unfold radialData radial; fun_prop⟩

theorem measurable_radialPath (θ : ℝ) : Measurable (radialPath θ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun B : FourPaths => radialData B θ x)
  have hx (i : Fin 4) : Measurable (fun B : FourPaths => B i x) :=
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  unfold radialData radial
  fun_prop

theorem radial_ratio (x : ℝ) (u v w : ℝ) :
    radial u v w / |x| = radial (u/x) (v/x) (w/x) := by
  unfold radial
  rw [div_pow,div_pow,div_pow,← add_div,← add_div,Real.sqrt_div (by positivity),
    Real.sqrt_sq_eq_abs]

theorem radial_outgoing {θ : ℝ} (hθ : 0 < θ) {B : FourPaths} (hb : ∀ i, Slopes (B i) 0)
    (l : Filter ℝ) (hl : l ∈ ({atTop,atBot} : Set (Filter ℝ))) :
    Tendsto (fun x => radialData B θ x / |x|) l (𝓝 (2*θ)) := by
  have h₀ : Tendsto (fun x => B 0 x / |x|) l (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,sub_zero,abs_div,abs_abs] using
      tendsto_iff_dist_tendsto_zero.mp (hb 0 l hl)
  have h₁ := (((((hb 1 l hl).add_const (2*θ)).pow 2).add ((hb 2 l hl).pow 2)).add
    ((hb 3 l hl).pow 2)).sqrt
  simp only [zero_add,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq (by positivity :
    0 ≤ 2*θ)] at h₁
  have h := h₀.add h₁
  rw [zero_add] at h
  have hh : ∀ᶠ x in l, x ≠ 0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl|rfl
    · exact (eventually_gt_atTop 0).mono fun _ hx => hx.ne'
    · exact (eventually_lt_atBot 0).mono fun _ hx => hx.ne
  apply h.congr'
  filter_upwards [hh] with x hx
  rw [radialData,add_div,radial_ratio x,add_div,mul_div_cancel_right₀ _ hx]
  rfl

theorem radial_in_V {θ : ℝ} (hθ : 0 < θ) {B : FourPaths} (hb : ∀ i, Slopes (B i) 0)
    (hz : ∀ i, B i 0 = 0) : radialPath θ B ∈ path '' V₀ θ := by
  have hu := (diffusive_regular hb hθ one_pos).2
  have ha : Admissible (radialPath θ B) := by
    change Admissible (radialData B θ)
    have he : diffusiveData B θ 1 = radialData B θ := by
      funext x
      simp only [diffusiveData,radialData,Real.sqrt_one,div_one,one_mul]
    exact he ▸ hu
  refine ⟨pack _ ha,⟨radial_outgoing hθ hb,?_⟩,rfl⟩
  change radialData B θ 0 = 0
  simp [radialData,radial,hz]

def cutPair (θ : ℝ) (f : C(ℝ,ℝ)) : InitialPair :=
  (⟨fun x => f x - max (4*θ*x) 0,by fun_prop⟩,
   ⟨fun x => f x - max (-(4*θ)*x) 0,by fun_prop⟩)

theorem measurable_cutPair (θ : ℝ) : Measurable (cutPair θ) := by
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.mpr fun x => ?_)
    (ContinuousMap.measurable_iff_eval.mpr fun x => ?_)
  · exact (ContinuousMap.measurable_eval x).sub_const _
  · exact (ContinuousMap.measurable_eval x).sub_const _

theorem cutPair_properties {θ : ℝ} (hθ : 0 < θ) {f : C(ℝ,ℝ)} (hf : f ∈ path '' V₀ θ) :
    let z := cutPair θ f
    z ∈ orderedPairs θ ∧ leftShock z.1 z.2 = 0 ∧ rightShock z.1 z.2 = 0 ∧
      (fun x => max (z.1 x) (z.2 x)) = f := by
  obtain ⟨p,hp,rfl⟩ := hf
  let z := cutPair θ (path p)
  have hg (x : ℝ) : z.2 x - z.1 x = 4*θ*x := by
    simp only [z,cutPair,ContinuousMap.coe_mk,neg_mul]
    cases le_total (4*θ*x) 0 with
    | inl h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    | inr h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  have hz : zeros z.1 z.2 = {0} := by
    ext x
    change z.1 x = z.2 x ↔ x = 0
    rw [eq_comm,← sub_eq_zero,hg,mul_eq_zero,or_iff_right (by positivity : 4*θ ≠ 0)]
  refine ⟨⟨splitV θ p,⟨⟨splitV_mem hθ hp.1,?_⟩,?_⟩,rfl⟩,?_,?_,?_⟩
  · intro x y hxy
    change z.2 x - z.1 x ≤ z.2 y - z.1 y
    rw [hg,hg]
    exact mul_le_mul_of_nonneg_left hxy (by positivity)
  · change z.1 0 = 0 ∧ z.2 0 = 0
    have h : path p 0 = 0 := hp.2
    simp [z,cutPair,h]
  · change leftShock z.1 z.2 = 0
    rw [leftShock,hz,csInf_singleton]
  · change rightShock z.1 z.2 = 0
    rw [rightShock,hz,csSup_singleton]
  · exact congrArg (fun p => ⇑(path p)) (join_splitV θ p)


def fronts (g : LandscapeField) (t : ℝ) (f : C(ℝ,ℝ)) :=
  (leftInterface (landscapeValue g) 0 t 0 f, rightInterface (landscapeValue g) 0 t 0 f)

def observeFronts (θ : ℝ) (z : Sheet × C(ℝ,ℝ)) :=
  (observe (z.1,cutPair θ z.2)).2

theorem measurable_observeFronts (θ : ℝ) : Measurable (observeFronts θ) :=
  (measurable_observe.comp
    (measurable_fst.prodMk ((measurable_cutPair θ).comp measurable_snd))).snd

theorem observeFronts_eq {g : LandscapeField} {C θ t : ℝ} {f : C(ℝ,ℝ)}
    (hθ : 0 < θ) (ht : 0 < t) (hb : GlobalParabolicBound (landscapeValue g) C)
    (ho : Quadrangle (landscapeValue g)) (hf : f ∈ path '' V₀ θ) :
    observeFronts θ (continuumLandscapeSlab 0 t ht g,f) = fronts g t f := by
  obtain ⟨hz,hl,hr,hm⟩ := cutPair_properties hθ hf
  simp only [observeFronts,observe_eq hθ ht hb ho hz,pairObservation,pairLeft,pairRight,
    hl,hr,hm,fronts]

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {F : Ω → C(ℝ,ℝ)} {ν : Measure C(ℝ,ℝ)}

/-- The two endpoints at a fixed time are determined in law by the
initial profile law and the directed landscape law. -/
theorem fronts_law [IsProbabilityMeasure Q] (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (hf : HasLaw F ν Q)
    (hi : IndepFun (forwardSheets ∘ L) F Q) (hv : ∀ᵐ f ∂ν, f ∈ path '' V₀ θ) :
    HasLaw (fun ω => fronts (L ω) t (F ω))
      (((P.toMeasure.map (continuumLandscapeSlab 0 t ht)).prod ν).map (observeFronts θ)) Q := by
  have hind : IndepFun (continuumLandscapeSlab 0 t ht ∘ L) F Q :=
    hi.comp (measurable_pi_apply (⟨t,ht⟩ : Ioi (0:ℝ))) measurable_id
  have hu := (hasLaw_map (P := P.toMeasure) (measurable_slab ht).aemeasurable).comp hl
  have hw := (hasLaw_map (measurable_observeFronts θ).aemeasurable).comp (hind.hasLaw_prod hu hf)
  apply hw.congr
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,hσ,h⟩ := hp
  rw [← hl.map_eq] at hc
  rw [← hf.map_eq] at hv
  filter_upwards [ae_of_ae_map hl.aemeasurable hc,landscape_quadrangle hσ h hl,
    ae_of_ae_map hf.aemeasurable hv] with ω hb ho hx
  exact (observeFronts_eq hθ ht hb ho hx).symm

end Shocks
end
