import Shocks.Transition
import StationaryHorizon.IndependentCut

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology
noncomputable section
namespace Shocks

theorem join_independent {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hi : IndepFun X (fun ω => (Y ω,Z ω)) Q) (hj : IndepFun Y Z Q) :
    IndepFun (fun ω => (X ω,Y ω)) Z Q := by
  have hX := hasLaw_map (P := Q) hx.aemeasurable
  have hY := hasLaw_map (P := Q) hy.aemeasurable
  have hZ := hasLaw_map (P := Q) hz.aemeasurable
  have hXY := (hi.comp measurable_id measurable_fst).hasLaw_prod hX hY
  have h := hi.hasLaw_prod hX (hj.hasLaw_prod hY hZ)
  have : IsProbabilityMeasure (Q.map X) := (Measure.isProbabilityMeasure_map_iff
    hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff
    hy.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Z) := (Measure.isProbabilityMeasure_map_iff
    hz.aemeasurable).mpr inferInstance
  apply (indepFun_iff_hasLaw_prodMk_prod hXY hZ).mpr
  exact (measurePreserving_prodAssoc (Q.map X) (Q.map Y) (Q.map Z)).symm.hasLaw.comp h

theorem pull_independent {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : Measure A} [IsProbabilityMeasure P] {L : Ω → A} (hl : HasLaw L P Q)
    {Y : A → B} {Z : A → C} (hy : Measurable Y) (hz : Measurable Z) (hi : IndepFun Y Z P) :
    IndepFun (Y ∘ L) (Z ∘ L) Q := by
  have hY := hasLaw_map (P := P) hy.aemeasurable
  have hZ := hasLaw_map (P := P) hz.aemeasurable
  exact (indepFun_iff_hasLaw_prodMk_prod (hY.comp hl) (hZ.comp hl)).mpr
    ((hi.hasLaw_prod hY hZ).comp hl)

def sampleSheet (T : Sheet) (z : ℚ × ℚ) := T (z.1,z.2)

theorem sample_embedding : MeasurableEmbedding sampleSheet := by
  have hc : Continuous sampleSheet :=
    continuous_pi fun z => continuous_eval_const ((z.1:ℝ),(z.2:ℝ))
  apply hc.measurableEmbedding
  intro p q he
  apply ContinuousMap.ext
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact congrFun ((hd.prodMap hd).equalizer p.continuous q.continuous he)

abbrev Domain := {z : Fin 4 → ℝ // z 2 < z 3}

def future (s : ℝ) (L : LandscapeField) (p : {p : Domain // s ≤ p.val 2}) :=
  L p.val

def recordTo (s r : ℝ) (L : LandscapeField) (i : Ioc s r × ℚ × ℚ) :=
  sampleSheet (continuumLandscapeSlab s i.1.val i.1.property.1 L) i.2

theorem measurable_recordTo (s r : ℝ) : Measurable (recordTo s r) :=
  Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp
    (measurable_slab i.1.property.1)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {L : Ω → LandscapeField} {n : ℕ} {F : Ω → Fin n → CFP} {s r t : ℝ}

theorem independent_record (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L) (hf : Measurable F)
    (hi : IndepFun F (future s ∘ L) Q) (hsr : s ≤ r) (hrt : r < t) :
    IndepFun (fun ω => (F ω,recordTo s r (L ω)))
      (continuumLandscapeSlab r t hrt ∘ L) Q := by
  let A (i : Ioc s r × ℚ × ℚ) : Domain :=
    continuumMetricPoint i.2.1 i.2.2 s i.1.val i.1.property.1
  let B (j : ℚ × ℚ) : Domain := continuumMetricPoint j.1 j.2 r t hrt
  have hAB : IndepFun (recordTo s r)
      (sampleSheet ∘ continuumLandscapeSlab r t hrt) P.toMeasure :=
    independent_time_cut h r A B (fun i => i.1.property.2) (fun _ => le_rfl)
  have he := pull_independent hl (measurable_recordTo s r)
    (sample_embedding.measurable.comp (measurable_slab hrt)) hAB
  let U (f : {p : Domain // s ≤ p.val 2} → ℝ) :=
    ((fun i => f ⟨A i,le_rfl⟩),(fun j => f ⟨B j,hsr⟩))
  have hu : Measurable U := (Measurable.of_eval fun i => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply _)
  have hd := join_independent hf ((measurable_recordTo s r).comp hm)
    ((sample_embedding.measurable.comp (measurable_slab hrt)).comp hm)
    (hi.comp measurable_id hu) he
  have eq : sample_embedding.invFun ∘ ((sampleSheet ∘ continuumLandscapeSlab r t hrt) ∘ L) =
      continuumLandscapeSlab r t hrt ∘ L :=
    funext fun ω => sample_embedding.leftInverse_invFun _
  rw [← eq]
  exact hd.comp measurable_id sample_embedding.measurable_invFun

end Shocks
end
