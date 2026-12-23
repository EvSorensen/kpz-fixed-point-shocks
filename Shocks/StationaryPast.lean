import Shocks.Windows
import Shocks.ReverseSystem

open MeasureTheory ProbabilityTheory Set Filter PathLaws.DL PathLaws.DL.Draft StationaryHorizon
noncomputable section
namespace Shocks

local instance : LocallyCompactSpace LandscapeDomain :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

variable {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {μ : Measure CFP} [IsProbabilityMeasure μ]

theorem earlier (n : ℕ) : -((n+1:ℕ):ℝ) < - (n:ℝ) := by simp

def windowSystem (h : IsContinuumLandscapeLaw σ P) (hi : InvariantPinned P μ) :
    ReverseSystem WindowState where
  law n := (P.toMeasure.map (clip (-n))).prod μ
  prob n := by
    have : IsProbabilityMeasure (P.toMeasure.map (clip (-n))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_clip _).aemeasurable).mpr inferInstance
    infer_instance
  step n := advance (earlier n)
  preserves n := advance_law h hi _

abbrev History := ℕ → WindowState

def frames (f : History) (n : ℕ) := (f n).1

theorem measurable_frames : Measurable frames :=
  Measurable.of_eval fun n => (measurable_pi_apply n).fst

theorem frames_eq {f : History} (hf : ∀ n, advance (earlier n) (f (n+1)) = f n)
    {i n : ℕ} (hin : i ≤ n) : clip (-i) (frames f n) = frames f i := by
  have he (k : ℕ) : clip (-k) (frames f (k+1)) = frames f k :=
    congrArg Prod.fst (hf k)
  induction n, hin using Nat.le_induction with
  | base =>
    conv_lhs => arg 2; rw [← he i]
    rw [clip_clip le_rfl,he]
  | succ n hin ih =>
    rw [← clip_clip (neg_le_neg (Nat.cast_le.mpr hin)),he n,ih]

variable {Q : Measure History}

theorem frames_law
    (hc : ∀ n : ℕ, HasLaw (fun f : History => f n) ((P.toMeasure.map (clip (-n))).prod μ) Q)
    (he : ∀ᵐ f ∂Q, ∀ n, advance (earlier n) (f (n+1)) = f n) :
    HasLaw frames (P.toMeasure.map clipSequence) Q := by
  let M (I : Finset ℕ) := (P.toMeasure.map clipSequence).map
    (fun w : ℕ → LandscapeField => fun i : I => w i.val)
  have hm (I : Finset ℕ) :
      Measurable (fun w : ℕ → LandscapeField => fun i : I => w i.val) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (P.toMeasure.map clipSequence) :=
    (Measure.isProbabilityMeasure_map_iff clipSequence_embedding.measurable.aemeasurable).mpr
      inferInstance
  let (I : Finset ℕ) : IsProbabilityMeasure (M I) :=
    (Measure.isProbabilityMeasure_map_iff (hm I).aemeasurable).mpr inferInstance
  refine ⟨measurable_frames.aemeasurable,IsProjectiveLimit.unique
    (α := fun _ : ℕ => LandscapeField) (P := M) ?_ (fun _ => rfl)⟩
  intro I
  let n := I.sup id
  have hl : HasLaw (fun f => frames f n) (P.toMeasure.map (clip (-n))) Q :=
    measurePreserving_fst.hasLaw.comp (hc n)
  let A := fun g : LandscapeField => fun i : I => clip (-(i.val:ℝ)) g
  have ha : Measurable A := Measurable.of_eval fun _ => measurable_clip _
  have hv := (hasLaw_map (P := P.toMeasure.map (clip (-n))) ha.aemeasurable).comp hl
  have hv' : HasLaw (fun f => fun i : I => frames f i.val)
      ((P.toMeasure.map (clip (-n))).map A) Q := by
    apply hv.congr
    filter_upwards [he] with f hf
    funext i
    exact (frames_eq hf (show i.val ≤ n from Finset.le_sup (f := id) i.property)).symm
  change (Q.map frames).map (fun w : ℕ → LandscapeField => fun i : I => w i.val) = _
  unfold M
  rw [Measure.map_map (hm I) measurable_frames,Measure.map_map (hm I)
    clipSequence_embedding.measurable]
  refine hv'.map_eq.trans ?_
  rw [Measure.map_map ha (measurable_clip _)]
  congr 1
  funext g i
  exact clip_clip (neg_le_neg (Nat.cast_le.mpr (Finset.le_sup (f := id) i.property))) g

def restore : History → LandscapeField := clipSequence_embedding.invFun ∘ frames

theorem measurable_restore : Measurable restore :=
  clipSequence_embedding.measurable_invFun.comp measurable_frames

theorem restore_law (hl : HasLaw frames (P.toMeasure.map clipSequence) Q) :
    HasLaw restore P.toMeasure Q ∧ ∀ᵐ f ∂Q, clipSequence (restore f) = frames f := by
  have he : clipSequence_embedding.invFun ∘ clipSequence = id :=
    funext clipSequence_embedding.leftInverse_invFun
  constructor
  · refine ⟨measurable_restore.aemeasurable,?_⟩
    unfold restore
    rw [← Measure.map_map clipSequence_embedding.measurable_invFun measurable_frames,
      hl.map_eq,Measure.map_map clipSequence_embedding.measurable_invFun
        clipSequence_embedding.measurable,he,Measure.map_id]
  · have hh : ∀ᵐ l ∂Q.map frames, clipSequence (clipSequence_embedding.invFun l) = l := by
      rw [hl.map_eq]
      exact clipSequence_embedding.ae_map_iff.mpr (.of_forall fun g =>
        congrArg clipSequence (clipSequence_embedding.leftInverse_invFun g))
    exact ae_of_ae_map hl.aemeasurable hh

def profile (n : ℕ) (f : History) : CFP := (f n).2

theorem measurable_profile (n : ℕ) : Measurable (profile n) :=
  (measurable_pi_apply n).snd

/-- The joint law at each integer time and the one-step evolution on
the common landscape. The clipped field records its entire future. -/
structure StationaryPast (P : ProbabilityMeasure LandscapeField) (μ : Measure CFP)
    (Q : Measure History) : Prop where
  fieldLaw : HasLaw restore P.toMeasure Q
  joint : ∀ n : ℕ, HasLaw (fun f => (clip (-n) (restore f),profile n f))
    ((P.toMeasure.map (clip (-n))).prod μ) Q
  update : ∀ᵐ f ∂Q, ∀ n : ℕ, pin (step
    (continuumLandscapeSlab (-((n+1:ℕ):ℝ)) (-n) (earlier n) (restore f))
    (profile (n+1) f)) = profile n f

theorem stationary_past (hp : IsDirectedLandscapeLaw P) (hi : InvariantPinned P μ) :
    ∃ Q : Measure History, IsProbabilityMeasure Q ∧ StationaryPast P μ Q := by
  obtain ⟨σ,_,h⟩ := hp
  obtain ⟨Q,hQ,hc,he⟩ := (windowSystem h hi).exists_process
  have hj (n : ℕ) : HasLaw (fun f : History => f n)
      ((P.toMeasure.map (clip (-n))).prod μ) Q := (hc n).hasLaw
  have hw : ∀ᵐ f ∂Q, ∀ n, advance (earlier n) (f (n+1)) = f n := he
  obtain ⟨hl,hf⟩ := restore_law (frames_law hj hw)
  refine ⟨Q,hQ,hl,fun n => (hj n).congr ?_,?_⟩
  · filter_upwards [hf] with f hF
    exact Prod.ext (congrFun hF n) rfl
  · filter_upwards [hf,hw] with f hF hs n
    have ht := congrArg Prod.snd (hs n)
    change pin (step (continuumLandscapeSlab _ _ (earlier n) (frames f (n+1)))
      (profile (n+1) f)) = profile n f at ht
    rw [← hF,clipSequence,clip_slab le_rfl] at ht
    exact ht

end Shocks
end
