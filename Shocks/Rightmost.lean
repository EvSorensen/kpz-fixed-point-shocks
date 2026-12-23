import Shocks.Localization
import Shocks.PairObservation
import Shocks.Transition

open MeasureTheory ProbabilityTheory Set Filter PathLaws.DL PathLaws.DL.Draft StationaryHorizon
noncomputable section
namespace Shocks

def score (x : ℝ) (z : Sheet × CFP) (y : ℝ) := path z.2 y + z.1 (y,x)

def winners (x : ℝ) (z : Sheet × CFP) := {y | ∀ u, score x z u ≤ score x z y}

theorem continuous_score (x : ℝ) :
    Continuous (fun p : (Sheet × CFP) × ℝ => score x p.1 p.2) :=
  (continuous_eval.comp ((continuous_path.comp (continuous_snd.comp continuous_fst)).prodMk
    continuous_snd)).add
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const)))

theorem closed_winners (x : ℝ) :
    IsClosed {p : (Sheet × CFP) × ℝ | p.2 ∈ winners x p.1} := by
  change IsClosed {p : (Sheet × CFP) × ℝ | ∀ u, score x p.1 u ≤ score x p.1 p.2}
  simp only [ofPred_forall]
  exact isClosed_iInter fun y => isClosed_le
    ((continuous_score x).comp (continuous_fst.prodMk (continuous_const (y := y)))) (continuous_score x)

theorem measurable_winners (x b : ℝ) :
    MeasurableSet {z | ∃ y, b ≤ y ∧ y ∈ winners x z} := by
  let K (n : ℕ) := Icc b (n:ℝ)
  let A (n : ℕ) := {p : (Sheet × CFP) × K n | (p.2:ℝ) ∈ winners x p.1}
  have h (n : ℕ) : IsClosed (Prod.fst '' A n) := by
    let : CompactSpace (K n) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isClosedMap_fst_of_compactSpace _ ((closed_winners x).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have he : {z | ∃ y, b ≤ y ∧ y ∈ winners x z} = ⋃ n : ℕ, Prod.fst '' A n := by
    ext z
    constructor
    · rintro ⟨y,hy,hw⟩
      obtain ⟨n,hn⟩ := exists_nat_gt y
      exact mem_iUnion.mpr ⟨n,⟨z,⟨y,hy,hn.le⟩⟩,hw,rfl⟩
    · intro hz
      obtain ⟨n,⟨w,y⟩,hw,rfl⟩ := mem_iUnion.mp hz
      exact ⟨y,y.property.1,hw⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (h n).measurableSet

open Classical in
def rightWinner (x : ℝ) (z : Sheet × CFP) : ℝ :=
  -cut_embedding.invFun (fun r => if ∃ y, -(r:ℝ) ≤ y ∧ y ∈ winners x z then 1 else 0)

theorem measurable_rightWinner (x : ℝ) : Measurable (rightWinner x) := by
  classical
  exact (cut_embedding.measurable_invFun.comp (Measurable.of_eval fun r =>
    Measurable.ite (measurable_winners x (-r)) measurable_const measurable_const)).neg

theorem rightWinner_eq {x a : ℝ} {z : Sheet × CFP} (ha : IsGreatest (winners x z) a) :
    rightWinner x z = a := by
  classical
  have he : (fun r : ℚ => if ∃ y, -(r:ℝ) ≤ y ∧ y ∈ winners x z then (1:ℝ) else 0) =
      cut (-a) := by
    funext r
    have hh : (∃ y, -(r:ℝ) ≤ y ∧ y ∈ winners x z) ↔ -a ≤ r := by
      rw [neg_le]
      exact ⟨by rintro ⟨y,hy,hw⟩; exact hy.trans (ha.2 hw),fun h => ⟨a,h,ha.1⟩⟩
    simp only [cut,hh]
  unfold rightWinner
  rw [he,cut_embedding.leftInverse_invFun,neg_neg]

variable {g : LandscapeField} {C s t : ℝ}

def best (g : LandscapeField) {s t : ℝ} (ht : s < t) (p : CFP) (x : ℝ) :=
  rightWinner x (continuumLandscapeSlab s t ht g,p)

theorem best_spec (hb : GlobalParabolicBound (landscapeValue g) C)
    (ht : s < t) (p : CFP) (x : ℝ) :
    IsGreatest {y | path p y + landscapeValue g y s x t =
      flow (landscapeValue g) s t (path p) x} (best g ht p x) := by
  let z := (continuumLandscapeSlab s t ht g,p)
  have he (y : ℝ) : path p y + landscapeValue g y s x t = score x z y := by
    rw [landscapeValue_eq g ht]
    rfl
  have hc := landscape_slice_continuous g s
  obtain ⟨⟨a,ha⟩,hu⟩ := (flow_regular hb hc ht p).2.spec x
  have hw : {y | path p y + landscapeValue g y s x t =
      flow (landscapeValue g) s t (path p) x} = winners x z := by
    ext y
    change (_ = _) ↔ ∀ u, score x z u ≤ score x z y
    simp only [← he]
    exact ⟨fun hy u => (hu u).trans_eq hy.symm,fun hy =>
      le_antisymm (hu y) (ha.ge.trans (hy a))⟩
  obtain ⟨R,_,hr⟩ := compact_cutoff hb hc (A := {p}) isCompact_singleton
    (K := {(x,t)}) isCompact_singleton (by rintro _ rfl; exact ht)
  have hk : IsCompact (winners x z) := by
    apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    · exact (closed_winners x).preimage (continuous_const.prodMk continuous_id)
    · rw [← hw]
      exact fun y hy => abs_le.mp (hr p rfl (x,t) rfl y hy)
  obtain ⟨b,hb'⟩ := hk.exists_isGreatest ⟨a,by rw [← hw]; exact ha⟩
  rw [hw,best,rightWinner_eq hb']
  exact hb'

theorem best_mono (hb : GlobalParabolicBound (landscapeValue g) C)
    (ho : Quadrangle (landscapeValue g)) (ht : s < t) (p : CFP) :
    Monotone (best g ht p) := by
  intro x y hxy
  let a := best g ht p x
  let b := best g ht p y
  by_contra! h
  have ha : path p a + landscapeValue g a s x t = flow (landscapeValue g) s t (path p) x :=
    (best_spec hb ht p x).1
  have hh : path p b + landscapeValue g b s y t = flow (landscapeValue g) s t (path p) y :=
    (best_spec hb ht p y).1
  have hu := (flow_regular hb (landscape_slice_continuous g s) ht p).2
  apply h.not_ge
  apply (best_spec hb ht p y).2
  change path p a + landscapeValue g a s y t = _
  linarith only [ho s t ht b a x y h.le hxy,ha,hh,(hu.spec x).2 b,(hu.spec y).2 a]

/-- Rightmost maximizers are consistent even when the variational problem
has ties. The intermediate location also realizes metric composition. -/
theorem best_restart {r : ℝ} (hb : GlobalParabolicBound (landscapeValue g) C)
    (ho : Quadrangle (landscapeValue g)) (hm : MetricComposition (landscapeValue g))
    (hsr : s < r) (hrt : r < t) {p q : CFP} {c : ℝ}
    (he : ∀ y, path q y = flow (landscapeValue g) s r (path p) y - c) (x : ℝ) :
    let u := best g (hsr.trans hrt) p x
    let b := best g hrt q x
    u = best g hsr p b ∧ landscapeValue g u s b r + landscapeValue g b r x t =
      landscapeValue g u s x t := by
  let L := landscapeValue g
  let u := best g (hsr.trans hrt) p x
  let b := best g hrt q x
  let a := best g hsr p b
  let V := flow L s r (path p)
  let W := flow L s t (path p) x
  let K := flow L r t (path q) x
  let H := (flow_regular hb (landscape_slice_continuous g s) hsr p).2
  have hu : path p u + L u s x t = W := (best_spec hb (hsr.trans hrt) p x).1
  have ha : path p a + L a s b r = V b := (best_spec hb hsr p b).1
  have hq : path q b + L b r x t = K := (best_spec hb hrt q x).1
  obtain ⟨v,hv⟩ := (hm u x s r t hsr hrt).1
  change L u s v r + L v r x t = L u s x t at hv
  have hv₁ : path p u + L u s v r ≤ V v := (H.spec v).2 u
  have hv₂ : path q v + L v r x t ≤ K :=
    ((flow_regular hb (landscape_slice_continuous g r) hrt q).2.spec x).2 v
  have ha₁ : L a s b r + L b r x t ≤ L a s x t :=
    (hm a x s r t hsr hrt).2 ⟨b,rfl⟩
  have ha₂ : path p a + L a s x t ≤ W :=
    ((flow_regular hb (landscape_slice_continuous g s) (hsr.trans hrt) p).2.spec x).2 a
  have h₁ : path q v = V v - c := he v
  have h₂ : path q b = V b - c := he b
  have hvb : v ≤ b := by
    apply (best_spec hb hrt q x).2
    change path q v + L v r x t = K
    linarith only [hu,ha,hq,hv,hv₁,hv₂,ha₁,ha₂,h₁,h₂]
  have hua : u ≤ a := by
    refine le_trans ?_ (best_mono hb ho hsr p hvb)
    apply (best_spec hb hsr p v).2
    change path p u + L u s v r = V v
    linarith only [hu,ha,hq,hv,hv₁,hv₂,ha₁,ha₂,h₁,h₂]
  have hau : a ≤ u := by
    apply (best_spec hb (hsr.trans hrt) p x).2
    change path p a + L a s x t = W
    linarith only [hu,ha,hq,hv,hv₁,hv₂,ha₁,ha₂,h₁,h₂]
  have heq := le_antisymm hua hau
  refine ⟨heq,?_⟩
  change L u s b r + L b r x t = L u s x t
  rw [heq]
  linarith only [hu,ha,hq,hv,hv₁,hv₂,ha₁,ha₂,h₁,h₂]

end Shocks
end
