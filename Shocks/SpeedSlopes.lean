import Shocks.Ancestors
import Shocks.Classification
import Shocks.JointFluctuations
import StationaryHorizon.BusemannLine
import StationaryHorizon.RaySpeed

open MeasureTheory ProbabilityTheory Set Filter PathLaws.DL PathLaws.DL.Draft StationaryHorizon Topology
noncomputable section
namespace Shocks

/-- In the reflected landscape the matching ray has direction −d and
starts at −x. The corresponding profile in the original coordinates has
slope 2d. -/
def referenceLine (g : LandscapeField) (d x : ℝ) : ℝ :=
  busemann (landscapeValue (flipField g)) (-d) .right (-x,0) (0,0)

def raySite (g : LandscapeField) (d x : ℝ) (n : ℕ) : ℝ :=
  -signedRay (flipField g) (-d) .right .left (-x,0) n

variable {g : LandscapeField}

theorem raySite_limit (h : RayEvent (flipField g)) (d x : ℝ) :
    Tendsto (fun n : ℕ => raySite g d x n / (n:ℝ)) atTop (𝓝 d) := by
  have ht := (h.signed_geodesic (-d) .right .left (-x,0)).1.2.comp tendsto_natCast_atTop_atTop
  simpa only [raySite,neg_div,neg_neg,Function.comp_apply] using ht.neg

theorem referenceLine_bound (h : RayEvent (flipField g)) (d x y : ℝ)
    {n : ℕ} (hn : 0 < n) :
    referenceLine g d x - referenceLine g d y ≤
      landscapeValue g (raySite g d x n) (-n) x 0 -
      landscapeValue g (raySite g d x n) (-n) y 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  let z := signedRay (flipField g) (-d) .right .left (-x,0) n
  have hc : Calibrated (flipField g) (-d) .right (-x,0) (z,n) :=
    (h.maxes_iff (p := (-x,0)) hp).mp (h.extreme (-d) .right .left (p := (-x,0)) hp).1
  have hu := hc.start_comparison h.toBusemannEvent hp (-y)
  rw [flip_value g hp,flip_value g hp,neg_neg,neg_neg,neg_zero] at hu
  have ha := h.add (-d) .right (-x,0) (-y,0) (0,0)
  change _ ≤ landscapeValue g (-z) (-n) x 0 - landscapeValue g (-z) (-n) y 0
  unfold referenceLine
  linarith only [hu,ha]

variable {f : History}

theorem Coherent.profile_bound (hf : Coherent f) (x y : ℝ) {n : ℕ} (hn : 0 < n) :
    path (profile 0 f) x - path (profile 0 f) y ≤
      landscapeValue (restore f) (ancestor f 0 x n) (-n) x 0 -
      landscapeValue (restore f) (ancestor f 0 x n) (-n) y 0 := by
  obtain ⟨_,hb⟩ := hf.regular.bound
  have he := hf.update 0 n hn
  have hu := ((flow_regular hb (landscape_slice_continuous _ _) (past_lt hn) (profile n f)).2.spec y).2
    (ancestor f 0 x n)
  have hx : path (profile n f) (ancestor f 0 x n) +
      landscapeValue (restore f) (ancestor f 0 x n) (-n) x (-((0:ℕ):ℝ)) =
      flow (landscapeValue (restore f)) (-n) (-((0:ℕ):ℝ)) (path (profile n f)) x := by
    rw [ancestor_eq f hn]
    exact (best_spec hb (past_lt hn) (profile n f) x).1
  rw [← he,pin_apply,pin_apply,sub_sub_sub_cancel_right]
  unfold layer
  rw [step_eq hb]
  change flow (landscapeValue (restore f)) (-n) (-((0:ℕ):ℝ)) (path (profile n f)) x -
    flow (landscapeValue (restore f)) (-n) (-((0:ℕ):ℝ)) (path (profile n f)) y ≤ _
  simp only [Nat.cast_zero,neg_zero] at hx hu ⊢
  linarith only [hu,hx]

theorem Coherent.upper_increment (hf : Coherent f) (hd : Directed f)
    (h : RayEvent (flipField (restore f))) {x y d : ℝ} (hxy : x ≤ y)
    (hs : speed 0 f y < d) :
    path (profile 0 f) y - path (profile 0 f) x ≤
      referenceLine (restore f) d y - referenceLine (restore f) d x := by
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hd 0 y).eventually_lt (raySite_limit h d x) hs)).exists
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu := hf.regular.ordered _ _ (neg_lt_zero.mpr hp) _ _ x y
    ((div_lt_div_iff_of_pos_right hp).mp he).le hxy
  linarith only [hu,hf.profile_bound y x hn,referenceLine_bound h d x y hn]

theorem Coherent.lower_increment (hf : Coherent f) (hd : Directed f)
    (h : RayEvent (flipField (restore f))) {x y d : ℝ} (hxy : x ≤ y)
    (hs : d < speed 0 f x) :
    referenceLine (restore f) d y - referenceLine (restore f) d x ≤
      path (profile 0 f) y - path (profile 0 f) x := by
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((raySite_limit h d y).eventually_lt (hd 0 x) hs)).exists
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu := hf.regular.ordered _ _ (neg_lt_zero.mpr hp) _ _ x y
    ((div_lt_div_iff_of_pos_right hp).mp he).le hxy
  linarith only [hu,hf.profile_bound x y hn,referenceLine_bound h d y x hn]

def LineSlopes (g : LandscapeField) :=
  ∀ d : ℚ, Slopes (referenceLine g d) (2*(d:ℝ))

theorem slope_of_brackets {l : Filter ℝ} {F : ℝ → ℝ} {d : ℝ}
    (hl : l ∈ ({atTop,atBot} : Set (Filter ℝ))) (hs : LineSlopes g)
    (h₁ : ∀ a : ℚ, (a:ℝ) < d → ∃ C, ∀ᶠ x in l, (referenceLine g a x + C) / x ≤ F x / x)
    (h₂ : ∀ b : ℚ, d < b → ∃ C, ∀ᶠ x in l, F x / x ≤ (referenceLine g b x + C) / x) :
    Tendsto (fun x => F x / x) l (𝓝 (2*d)) := by
  have he (b : ℚ) (C : ℝ) : Tendsto (fun x => (referenceLine g b x + C) / x) l (𝓝 (2*(b:ℝ))) := by
    have hc : Tendsto (fun x => C / x) l (𝓝 0) := by
      simp only [div_eq_mul_inv]
      simp only [mem_insert_iff,mem_singleton_iff] at hl
      rcases hl with rfl|rfl
      · simpa using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).const_mul C
      · simpa using (tendsto_inv_atBot_zero : Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 0)).const_mul C
    have h := hs b l hl
    simp_rw [add_div]
    simpa only [add_zero] using h.add hc
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨a,hra,had⟩ := exists_rat_btwn (show r/2 < d by linarith)
    obtain ⟨C,hC⟩ := h₁ a had
    filter_upwards [hC,(he a C).eventually (Ioi_mem_nhds (show r < 2*(a:ℝ) by linarith))]
      with x hx hx'
    exact lt_of_lt_of_le hx' hx
  · intro r hr
    obtain ⟨b,hdb,hbr⟩ := exists_rat_btwn (show d < r/2 by linarith)
    obtain ⟨C,hC⟩ := h₂ b hdb
    filter_upwards [hC,(he b C).eventually (Iio_mem_nhds (show 2*(b:ℝ) < r by linarith))]
      with x hx hx'
    exact lt_of_le_of_lt hx hx'

theorem ordered_endSlopes (hf : Coherent f) (hd : Directed f)
    (h : RayEvent (flipField (restore f))) (hs : LineSlopes (restore f))
    {a b : ℝ} (ha : ∀ᶠ x in atBot, speed 0 f x = a) (hb : ∀ᶠ x in atTop, speed 0 f x = b) :
    EndSlopes (profile 0 f) a b := by
  let F := path (profile 0 f)
  let G := referenceLine (restore f)
  obtain ⟨p,hp⟩ := ha.exists
  obtain ⟨q,hq⟩ := hb.exists
  constructor
  · apply slope_of_brackets (by simp) hs
    · intro d hd'
      refine ⟨F p - G d p,?_⟩
      filter_upwards [ha,eventually_le_atBot p,eventually_lt_atBot (0:ℝ)] with x hx hx' hx₀
      rw [div_eq_mul_inv,div_eq_mul_inv]
      apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr hx₀.le)
      have he := hf.lower_increment hd h hx' (hd'.trans_eq hx.symm)
      change F x ≤ G d x + (F p - G d p)
      change G d p - G d x ≤ F p - F x at he
      linarith only [he]
    · intro d hd'
      refine ⟨F p - G d p,?_⟩
      filter_upwards [eventually_le_atBot p,eventually_lt_atBot (0:ℝ)] with x hx hx₀
      rw [div_eq_mul_inv,div_eq_mul_inv]
      apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr hx₀.le)
      have he := hf.upper_increment hd h hx (hp.trans_lt hd')
      change G d x + (F p - G d p) ≤ F x
      change F p - F x ≤ G d p - G d x at he
      linarith only [he]
  · apply slope_of_brackets (by simp) hs
    · intro d hd'
      refine ⟨F q - G d q,?_⟩
      filter_upwards [eventually_ge_atTop q,eventually_gt_atTop (0:ℝ)] with x hx hx₀
      apply div_le_div_of_nonneg_right _ hx₀.le
      have he := hf.lower_increment hd h hx (hd'.trans_eq hq.symm)
      change G d x + (F q - G d q) ≤ F x
      change G d x - G d q ≤ F x - F q at he
      linarith only [he]
    · intro d hd'
      refine ⟨F q - G d q,?_⟩
      filter_upwards [hb,eventually_ge_atTop q,eventually_gt_atTop (0:ℝ)] with x hx hx' hx₀
      apply div_le_div_of_nonneg_right _ hx₀.le
      have he := hf.upper_increment hd h hx' (hx.trans_lt hd')
      change F x ≤ G d x + (F q - G d q)
      change F x - F q ≤ G d x - G d q at he
      linarith only [he]

variable {P : ProbabilityMeasure LandscapeField}

theorem lineSlopes_ae (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, LineSlopes g := by
  obtain ⟨G,_,hc,ha,he⟩ := busemann_line hp 0
  have hs := ae_all_iff.mpr fun d : ℚ => horizon_slopes ha hc (-(d:ℝ))
  filter_upwards [(flip_preserving hp).quasiMeasurePreserving.ae he,
    (flip_preserving hp).quasiMeasurePreserving.ae hs] with g hw hv d l hl
  have hq : ∀ x, referenceLine g d x = (G (flipField g) (-(d:ℝ))).val (-x) :=
    fun x => (hw _ _).1
  simp only [mem_insert_iff,mem_singleton_iff] at hl
  rcases hl with rfl|rfl
  · have hx := (hv d atBot (by simp)).comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_apply,hq,div_neg,neg_neg,mul_neg] using hx.neg
  · have hx := (hv d atTop (by simp)).comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_apply,hq,div_neg,neg_neg,mul_neg] using hx.neg

end Shocks
end
