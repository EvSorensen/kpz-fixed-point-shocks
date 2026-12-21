import Shocks.IncrementComparison
import Shocks.NuFluctuations

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

def tick (n : ℕ) : ℝ := (n:ℝ)+1

theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity

theorem tick_top : Tendsto tick atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

theorem tick_shift (n k : ℕ) : tick (n+(k+1)) = tick n + tick k := by
  simp only [tick,Nat.cast_add,Nat.cast_one]
  ring

def snapshot (n : ℕ) (L : LandscapeField) (p : CFP) :=
  step (continuumLandscapeSlab 0 (tick n) (tick_pos n) L) p

def pin (p : CFP) := lowerBy p (path p 0)

theorem continuous_pin : Continuous pin :=
  continuous_lowerBy.comp (continuous_id.prodMk ((continuous_eval_const 0).comp continuous_path))

theorem pin_apply (p : CFP) (x : ℝ) : path (pin p) x = path p x - path p 0 := rfl

def frame (p : CFP × CFP) : InitialPair := (path (pin p.1),path (pin p.2))

theorem measurable_frame : Measurable frame :=
  ((continuous_path.comp continuous_pin).comp continuous_fst).measurable.prodMk
    ((continuous_path.comp continuous_pin).comp continuous_snd).measurable

def snapPair (n : ℕ) (L : LandscapeField) (p : CFP × CFP) :=
  (snapshot n L p.1,snapshot n L p.2)

def offset (p : CFP × CFP) := path p.2 0 - path p.1 0

theorem centered_join (p : CFP × CFP) (x : ℝ) :
    path (pin (joinProfiles p)) x = max ((frame p).1 x) (offset p + (frame p).2 x) -
      max 0 (offset p) := by
  change max (path p.1 x) (path p.2 x) - max (path p.1 0) (path p.2 0) =
    max (path p.1 x - path p.1 0)
      (path p.2 0 - path p.1 0 + (path p.2 x - path p.2 0)) -
    max 0 (path p.2 0 - path p.1 0)
  grind

variable {Ω : Type*} [MeasurableSpace Ω] {L : Ω → LandscapeField}

theorem measurable_snapshot (hm : Measurable L) {p : Ω → CFP} (hp : Measurable p) (n : ℕ) :
    Measurable (fun ω => snapshot n (L ω) (p ω)) :=
  by
    have h := measurable_step.comp (((measurable_slab (tick_pos n)).comp hm).prodMk hp)
    exact h

theorem measurable_snapPair (hm : Measurable L) {p : Ω → CFP × CFP}
    (hp : Measurable p) (n : ℕ) :
    Measurable (fun ω => snapPair n (L ω) (p ω)) :=
  (measurable_snapshot hm hp.fst n).prodMk (measurable_snapshot hm hp.snd n)

theorem measurable_offset : Measurable offset :=
  (((continuous_eval_const 0).comp continuous_path).comp continuous_snd).measurable.sub
    (((continuous_eval_const 0).comp continuous_path).comp continuous_fst).measurable

theorem centered_restart {g : LandscapeField} {C : ℝ}
    (hb : GlobalParabolicBound (landscapeValue g) C)
    (hm : MetricComposition (landscapeValue g)) (n k : ℕ) (p : CFP) :
    let r := tick n
    let t := tick n + tick k
    let T := continuumLandscapeSlab r t (lt_add_of_pos_right r (tick_pos k)) g
    sSup (range fun z => path (pin (snapshot n g p)) z + T (z,0)) =
      path (snapshot (n+(k+1)) g p) 0 - path (snapshot n g p) 0 := by
  let r := tick n
  let t := tick n + tick k
  have hr : 0 < r := tick_pos n
  have ht : r < t := lt_add_of_pos_right r (tick_pos k)
  let q := pin (snapshot n g p)
  have h₁ := (flow_regular hb (landscape_slice_continuous g 0) hr p).2
  have h₂ := (flow_regular hb (landscape_slice_continuous g 0) (hr.trans ht) p).2
  have h₃ := (flow_regular hb (landscape_slice_continuous g r) ht q).2
  have hh : flow (landscapeValue g) r t (path q) 0 =
      flow (landscapeValue g) 0 t (path p) 0 - path (snapshot n g p) 0 := by
    refine evolve_composition hm hr ht h₁ h₂ h₃ (c := path (snapshot n g p) 0) ?_ 0
    intro z
    change ((path (snapshot n g p) z - path (snapshot n g p) 0 : ℝ) : EReal) = _
    unfold snapshot
    rw [step_eq hb]
    rfl
  rw [flow_eq_score_sup h₃,show (fun z => path q z + landscapeValue g z r 0 t) =
    (fun z => path q z + continuumLandscapeSlab r t ht g (z,0)) from
      funext fun z => congrArg _ (landscapeValue_eq g ht z 0)] at hh
  have he : path (snapshot (n+(k+1)) g p) 0 = flow (landscapeValue g) 0 t (path p) 0 := by
    unfold snapshot
    rw [step_eq hb]
    change flow (landscapeValue g) 0 (tick (n+(k+1))) (path p) 0 = _
    rw [tick_shift]
  exact hh.trans (congrArg (fun x => x - path (snapshot n g p) 0) he.symm)

theorem gap_restart {g : LandscapeField} {C : ℝ}
    (hb : GlobalParabolicBound (landscapeValue g) C)
    (hm : MetricComposition (landscapeValue g)) (n k : ℕ) (p : CFP × CFP) :
    rawGap (continuumLandscapeSlab (tick n) (tick n+tick k)
      (lt_add_of_pos_right _ (tick_pos k)) g, frame (snapPair n g p)) 0 =
      offset (snapPair (n+(k+1)) g p) - offset (snapPair n g p) := by
  simp only [rawGap,frame,snapPair,offset,centered_restart hb hm n k]
  ring

end Shocks
end


open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

theorem Slopes.drift {f : ℝ → ℝ} {d : ℝ} (h : Slopes f (2*d)) :
    PrescribedDrift (fun x => (f x : EReal)) d := by
  have ht : Tendsto (slopeAt (fun x => (f x : EReal))) atTop (𝓝 ((2*d:ℝ):EReal)) := by
    rw [show slopeAt (fun x => (f x : EReal)) = _ from funext (slopeAt_real f)]
    exact EReal.tendsto_coe.mpr (h _ (by simp))
  have hb : Tendsto (slopeAt (fun x => (f x : EReal))) atBot (𝓝 ((2*d:ℝ):EReal)) := by
    rw [show slopeAt (fun x => (f x : EReal)) = _ from funext (slopeAt_real f)]
    exact EReal.tendsto_coe.mpr (h _ (by simp))
  rw [PrescribedDrift,ht.limsup_eq,hb.liminf_eq]
  exact ⟨fun hz => by simp [hz],fun hp => ⟨ht,EReal.coe_lt_coe_iff.mpr (by linarith)⟩,
    fun hn => ⟨hb,EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩

local instance : Nonempty CFP := ⟨constantProfile 0⟩

def unpackPair (z : InitialPair) : CFP × CFP :=
  (path_embedding.invFun z.1,path_embedding.invFun z.2)

theorem measurable_unpackPair : Measurable unpackPair :=
  (path_embedding.measurable_invFun.comp measurable_fst).prodMk
    (path_embedding.measurable_invFun.comp measurable_snd)

theorem unpackPair_eq {θ : ℝ} {z : InitialPair} (hz : z ∈ orderedPairs θ) :
    path (unpackPair z).1 = z.1 ∧ path (unpackPair z).2 = z.2 := by
  obtain ⟨⟨p,q⟩,_,rfl⟩ := hz
  exact ⟨congrArg path (path_embedding.leftInverse_invFun p),
    congrArg path (path_embedding.leftInverse_invFun q)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath} {θ : ℝ}

def observed (L : Ω → LandscapeField) (f : Ω → CFP × CFP) (n : ℕ) (ω : Ω) :=
  frame (snapPair n (L ω) (f ω))

theorem measurable_observed (hm : Measurable L) {f : Ω → CFP × CFP} (hf : Measurable f)
    (n : ℕ) : Measurable (observed L f n) :=
  measurable_frame.comp (measurable_snapPair hm hf n)

def reference (G : Ω → ℝ → PinnedPath) (θ : ℝ) :=
  unpackPair ∘ horizonPair G θ

theorem reference_paths (ha : HorizonLaws Q G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (hθ : 0 < θ) :
    ∀ᵐ ω ∂Q, path (reference G θ ω).1 = (G ω (-θ)).val ∧
      path (reference G θ ω).2 = (G ω θ).val := by
  filter_upwards [horizon_mem_X ha hd hθ] with ω hω
  obtain ⟨p,q,hp,hq,hx⟩ := hω
  exact unpackPair_eq (z := horizonPair G θ ω) (θ := θ) ⟨(p,q),hx,Prod.ext hp hq⟩

theorem observed_eq {g : LandscapeField} {C : ℝ}
    (hb : GlobalParabolicBound (landscapeValue g) C) (p : CFP × CFP) (n : ℕ) (x : ℝ) :
    (frame (snapPair n g p)).1 x = flow (landscapeValue g) 0 (tick n) (path p.1) x -
      flow (landscapeValue g) 0 (tick n) (path p.1) 0 ∧
    (frame (snapPair n g p)).2 x = flow (landscapeValue g) 0 (tick n) (path p.2) x -
      flow (landscapeValue g) 0 (tick n) (path p.2) 0 := by
  simp only [frame,snapPair,pin_apply,snapshot,step_eq hb]
  exact ⟨rfl,rfl⟩

theorem reference_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    (hθ : 0 < θ) (n : ℕ) :
    IdentDistrib (observed L (reference G θ) n) (horizonPair G θ) Q Q := by
  obtain ⟨Y,_,he,hy⟩ := landscape_invariance hσ h hl hm hg hd ha hi _ (tick_pos n)
  have hp : Measurable (fun z : CadlagPath C(ℝ,ℝ) => (z.val (-θ),z.val θ)) :=
    (measurable_eval _).prodMk (measurable_eval _)
  have hv : IdentDistrib (fun ω => ((Y ω).val (-θ),(Y ω).val θ)) (horizonPair G θ) Q Q :=
    he.comp hp
  have hc := (measurable_observed hm
    (measurable_unpackPair.comp (measurable_horizonPair hg θ)) n).aemeasurable (μ := Q)
  refine (IdentDistrib.of_ae_eq hc ?_).trans hv
  obtain ⟨C,_,hb⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  rw [← hl.map_eq] at hb
  filter_upwards [reference_paths ha hd hθ,hy,ae_of_ae_map hl.aemeasurable hb] with ω he' hw hL
  apply Prod.ext
  · ext x
    have hx := (observed_eq hL (reference G θ ω) n x).1
    rw [he'.1] at hx
    exact hx.trans (hw _ _).symm
  · ext x
    have hx := (observed_eq hL (reference G θ ω) n x).2
    rw [he'.2] at hx
    exact hx.trans (hw _ _).symm

end Shocks
end

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped ENNReal

noncomputable section
namespace Shocks

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath} {θ : ℝ}

theorem observed_match (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    (hθ : 0 < θ) {f : Ω → CFP × CFP} (hf : ∀ᵐ ω ∂Q, f ω ∈ Y θ)
    {R : ℝ} (hr : 0 < R) :
    Tendsto (fun n => Q {ω | pairMatch R (observed L f n ω)
      (observed L (reference G θ) n ω)}) atTop (𝓝 1) := by
  let d : Fin 2 → ℝ := ![-θ,θ]
  let p (ω : Ω) : Fin 2 → CFP := ![(f ω).1,(f ω).2]
  let F := fun ω i x => (path (p ω i) x : EReal)
  have hp : ∀ᵐ ω ∂Q, ∀ i, IsUC (F ω i) ∧ PrescribedDrift (F ω i) (d i) := by
    filter_upwards [hf] with ω hω i
    have hw : Slopes (path (p ω i)) (2*d i) := by
      fin_cases i
      · change Slopes (path (f ω).1) (2 * -θ)
        rw [mul_neg]
        exact hω.1
      · exact hω.2
    exact ⟨hw.toUC (path (p ω i)).continuous, hw.drift⟩
  obtain ⟨C,_,hb⟩ := landscape_parabolic_bound (P := P) ⟨σ,hσ,h⟩
  rw [← hl.map_eq] at hb
  have hb' := ae_of_ae_map hl.aemeasurable hb
  have h₁ : ∀ᵐ ω ∂Q, SliceContinuous (landscapeValue (L ω)) 0 ∧
      Quadrangle (landscapeValue (L ω)) ∧ ∃ c, GlobalParabolicBound (landscapeValue (L ω)) c := by
    filter_upwards [hb',landscape_quadrangle hσ h hl] with ω hw ho
    exact ⟨landscape_slice_continuous _ _,ho,_,hw⟩
  have hs := ha.attractiveness (L := landscapeValue ∘ L) hg hd h₁ (fun t ht => by
    obtain ⟨Z,_,he,hz⟩ := landscape_invariance hσ h hl hm hg hd ha hi t ht
    exact ⟨Z,he,hz⟩) hp hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hs.comp tick_top) tendsto_const_nhds
    (fun n => measure_mono_ae ?_) (fun _ => prob_le_one)
  filter_upwards [hb',reference_paths ha hd hθ] with ω hw hh
  intro hω x hx
  have ha' := observed_eq hw (f ω) n x
  have hb'' := observed_eq hw (reference G θ ω) n x
  rw [hh.1,hh.2] at hb''
  exact ⟨ha'.1.trans ((hω 0 x hx).trans hb''.1.symm),
    ha'.2.trans ((hω 1 x hx).trans hb''.2.symm)⟩

end Shocks
end
