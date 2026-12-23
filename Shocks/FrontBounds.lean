import Shocks.Interfaces

open Filter Set Topology StationaryHorizon Real

noncomputable section
namespace Shocks

variable {L : Field} {f : ℝ → ℝ} {t p : ℝ}

theorem competition_mono (hq : Quadrangle L) (ht : 0 < t)
    (hm : Maximizes L 0 t f) : Monotone (competition L 0 t p f) := by
  let H (x z : ℝ) := f z + L z 0 x t
  let R (x : ℝ) := sSup (H x '' Ici p)
  let U (x : ℝ) := sSup (H x '' Iic p)
  have h (x : ℝ) (S : Set ℝ) : BddAbove (H x '' S) := by
    refine ⟨flow L 0 t f x,?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact (hm.spec x).2 z
  intro x y hxy
  change R x - U x ≤ R y - U y
  suffices R x ≤ R y - U y + U x by linarith
  apply csSup_le (nonempty_Ici.image _)
  rintro _ ⟨a,ha,rfl⟩
  suffices U y ≤ R y + U x - H x a by linarith
  apply csSup_le (nonempty_Iic.image _)
  rintro _ ⟨b,hb,rfl⟩
  have hu : H x b ≤ U x := le_csSup (h x _) (mem_image_of_mem _ hb)
  have hr : H y a ≤ R y := le_csSup (h y _) (mem_image_of_mem _ ha)
  have hd := hq 0 t ht b a x y (le_trans hb ha) hxy
  dsimp only [H] at hu hr ⊢
  linarith only [hu,hr,hd]

theorem front_brackets {x y : ℝ} (hm : Monotone (competition L 0 t p f))
    (hx : competition L 0 t p f x < 0) (hy : 0 < competition L 0 t p f y) :
    x ≤ leftInterface L 0 t p f ∧ leftInterface L 0 t p f ≤ y ∧
    x ≤ rightInterface L 0 t p f ∧ rightInterface L 0 t p f ≤ y := by
  have hl : x ∈ lowerBounds {z | 0 ≤ competition L 0 t p f z} :=
    fun z hz => le_of_not_gt fun h => hx.not_ge (le_trans hz (hm h.le))
  have hr : y ∈ upperBounds {z | competition L 0 t p f z ≤ 0} :=
    fun z hz => le_of_not_gt fun h => hy.not_ge (le_trans (hm h.le) hz)
  exact ⟨le_csInf ⟨y,hy.le⟩ hl,csInf_le ⟨x,hl⟩ hy.le,
    le_csSup ⟨y,hr⟩ hx.le,csSup_le ⟨x,hx.le⟩ hr⟩

end Shocks
end
