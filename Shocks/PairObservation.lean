import Shocks.Feller
import Shocks.Fluctuations
import StationaryHorizon.LandscapeBound
import StationaryHorizon.VariationalMeasurability

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag StationaryHorizon Filter Set Topology
open scoped NNReal

noncomputable section
namespace Shocks

def cut (x : ℝ) (r : ℚ) : ℝ := if x ≤ (r:ℝ) then 1 else 0

theorem cut_embedding : MeasurableEmbedding cut := by
  have hm : Measurable cut :=
    Measurable.of_eval fun r => Measurable.ite (measurableSet_Iic (a := (r:ℝ)))
      measurable_const measurable_const
  apply hm.measurableEmbedding
  have hn {x y : ℝ} (h : x < y) : cut x ≠ cut y := by
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    intro he
    simpa [cut,hr.le,hr'.not_ge] using congrFun he r
  intro x y he
  exact le_antisymm (le_of_not_gt fun h => hn h he.symm) (le_of_not_gt fun h => hn h he)

/-- Recover both endpoints from rational sign observations. This is a total
Borel function even when a sample outside the crossing event is supplied. -/
def readLeft (f : ℝ → ℝ) : ℝ :=
  cut_embedding.invFun (fun r => if 0 ≤ f (r:ℝ) then 1 else 0)

def readRight (f : ℝ → ℝ) : ℝ :=
  -cut_embedding.invFun (fun r => if f (-(r:ℝ)) ≤ 0 then 1 else 0)

theorem recover_edges {f : ℝ → ℝ} (h : Crossing (fun _ => 0) f) :
    readLeft f = leftShock (fun _ => 0) f ∧ readRight f = rightShock (fun _ => 0) f := by
  have hl : (fun r : ℚ => if 0 ≤ f (r:ℝ) then (1:ℝ) else 0) =
      cut (leftShock (fun _ => 0) f) := by
    funext r
    simp only [cut,h.left_iff]
  have hr : (fun r : ℚ => if f (-(r:ℝ)) ≤ 0 then (1:ℝ) else 0) =
      cut (-(rightShock (fun _ => 0) f)) := by
    funext r
    simp only [cut,neg_le, h.right_iff]
  unfold readLeft readRight
  rw [hl,hr,cut_embedding.leftInverse_invFun _,cut_embedding.leftInverse_invFun _,neg_neg]
  exact ⟨rfl,rfl⟩

abbrev InitialPair := C(ℝ,ℝ) × C(ℝ,ℝ)
abbrev PairInput := C(ℝ × ℝ,ℝ) × InitialPair

def rawGap (z : PairInput) (x : ℝ) :=
  sSup (range fun y => z.2.2 y + z.1 (y,x)) -
    sSup (range fun y => z.2.1 y + z.1 (y,x))

theorem measurable_rawGap (x : ℝ) : Measurable (fun z => rawGap z x) := by
  have hm (u : PairInput → C(ℝ,ℝ)) (hu : Continuous u) :
      Measurable (fun z : PairInput => sSup (range fun y => u z y + z.1 (y,x))) :=
    measurable_variational_value (F := fun z y => u z y + z.1 (y,x)) fun y =>
      ((continuous_eval_const y).comp hu).add ((continuous_eval_const _).comp continuous_fst)
  exact (hm _ continuous_snd.snd).sub (hm _ continuous_snd.fst)

def observe (z : PairInput) := (rawGap z 0, readLeft (rawGap z), readRight (rawGap z))

theorem measurable_observe : Measurable observe := by
  refine (measurable_rawGap 0).prodMk (Measurable.prodMk ?_ ?_)
  · exact cut_embedding.measurable_invFun.comp (Measurable.of_eval fun r =>
      Measurable.ite (measurableSet_le measurable_const (measurable_rawGap _))
        measurable_const measurable_const)
  · exact (cut_embedding.measurable_invFun.comp (Measurable.of_eval fun r =>
      Measurable.ite (measurableSet_le (measurable_rawGap _) measurable_const)
        measurable_const measurable_const)).neg

def pairHeight (g : LandscapeField) (f : InitialPair) (t x : ℝ) :=
  flow (landscapeValue g) 0 t f.2 x - flow (landscapeValue g) 0 t f.1 x

def pairLeft (g : LandscapeField) (f : InitialPair) (t : ℝ) :=
  leftInterface (landscapeValue g) 0 t (leftShock f.1 f.2) (fun x => max (f.1 x) (f.2 x))

def pairRight (g : LandscapeField) (f : InitialPair) (t : ℝ) :=
  rightInterface (landscapeValue g) 0 t (rightShock f.1 f.2) (fun x => max (f.1 x) (f.2 x))

def pairObservation (g : LandscapeField) (f : InitialPair) (t : ℝ) :=
  (pairHeight g f t 0,pairLeft g f t,pairRight g f t)

def orderedPairs (θ : ℝ) := Prod.map path path '' X₀ θ

theorem measurableSet_orderedPairs (θ : ℝ) : MeasurableSet (orderedPairs θ) :=
  (path_embedding.prodMap path_embedding).measurableSet_image.mpr (measurableSet_X₀ θ)

theorem observe_eq {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) {g : LandscapeField}
    {C : ℝ} (hb : GlobalParabolicBound (landscapeValue g) C)
    (ho : Quadrangle (landscapeValue g)) {f : InitialPair} (hf : f ∈ orderedPairs θ) :
    observe (continuumLandscapeSlab 0 t ht g,f) = pairObservation g f t := by
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := hf
  have hc := landscape_slice_continuous g 0
  have he := difference_properties hb hc ho ht hθ hx.1
  have hJ : rawGap (continuumLandscapeSlab 0 t ht g,Prod.map path path (p,q)) =
      difference (landscapeValue g) p q t := by
    funext x
    rw [difference,flow_eq_score_sup (flow_regular hb hc ht q).2,
      flow_eq_score_sup (flow_regular hb hc ht p).2]
    simp only [landscapeValue_eq g ht,rawGap,Prod.map_apply]
  have hr := recover_edges (crossing_zero (by positivity : 0 < 4*θ) he.1.1 he.1.2.1 he.1.2.2)
  unfold observe
  rw [hJ,hr.1,hr.2,he.2.1,he.2.2]
  rfl

end Shocks
end
