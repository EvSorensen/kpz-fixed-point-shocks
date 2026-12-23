import Shocks.PastEvolution
import Shocks.Rightmost
import Shocks.Escape
import Shocks.IntegerDirection
import StationaryHorizon.Main

open MeasureTheory ProbabilityTheory Set Filter PathLaws.DL PathLaws.DL.Draft StationaryHorizon Topology
noncomputable section
namespace Shocks

variable {P : ProbabilityMeasure LandscapeField} {σ : ProbabilityMeasure Sheet}
    {μ : Measure CFP} {Q : Measure History}


/-- The rightmost ancestor at time −n of the point (x,−m). -/
def ancestor (f : History) (m : ℕ) (x : ℝ) (n : ℕ) :=
  if h : m < n then rightWinner x (layer f h,profile n f) else x

theorem ancestor_eq (f : History) {m n : ℕ} (h : m < n) (x : ℝ) :
    ancestor f m x n = best (restore f) (past_lt h) (profile n f) x := by
  simp only [ancestor,dite_eq_left h,best,layer]

theorem measurable_ancestor (m : ℕ) (x : ℝ) (n : ℕ) :
    Measurable (fun f => ancestor f m x n) := by
  by_cases h : m < n
  · simp only [ancestor,dite_eq_left h]
    exact (measurable_rightWinner x).comp ((measurable_layer h).prodMk (measurable_profile n))
  · simp only [ancestor,dite_eq_right h]
    exact measurable_const

def speed (m : ℕ) (f : History) (x : ℝ) :=
  limsup (fun n : ℕ => ancestor f m x n / (n:ℝ)) atTop

theorem measurable_speed (m : ℕ) (x : ℝ) : Measurable (fun f => speed m f x) :=
  Measurable.limsup fun n => (measurable_ancestor m x n).div_const _

structure Coherent (f : History) : Prop where
  regular : RegularLandscape (restore f)
  update : ∀ m n : ℕ, ∀ h : m < n, pin (step (layer f h) (profile n f)) = profile m f

theorem StationaryPast.coherent (hh : StationaryPast P μ Q) (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ f ∂Q, Coherent f := by
  have hl := landscape_regular hp
  rw [← hh.fieldLaw.map_eq] at hl
  filter_upwards [ae_of_ae_map hh.fieldLaw.aemeasurable hl,hh.evolution hp] with f hw he
  exact ⟨hw,he⟩

variable {f : History}

theorem Coherent.monotone (hf : Coherent f) (m n : ℕ) :
    Monotone (fun x => ancestor f m x n) := by
  by_cases h : m < n
  · obtain ⟨_,hb⟩ := hf.regular.bound
    simp only [ancestor_eq f h]
    exact best_mono hb hf.regular.ordered _ _
  · simp only [ancestor,dite_eq_right h]
    exact monotone_id

theorem Coherent.consistent (hf : Coherent f) {s m n : ℕ} (hsm : s < m) (hmn : m < n)
    (x : ℝ) :
    let L := landscapeValue (restore f)
    let a := ancestor f s x n
    let b := ancestor f s x m
    a = ancestor f m b n ∧ L a (-n) b (-m) + L b (-m) x (-s) = L a (-n) x (-s) := by
  obtain ⟨_,hb⟩ := hf.regular.bound
  have he (y : ℝ) : path (profile m f) y =
      flow (landscapeValue (restore f)) (-n) (-m) (path (profile n f)) y -
      path (step (layer f hmn) (profile n f)) 0 := by
    rw [← hf.update m n hmn,pin_apply]
    unfold layer
    rw [step_eq hb]
    rfl
  simp only [ancestor_eq f hmn,ancestor_eq f hsm,ancestor_eq f (hsm.trans hmn)]
  exact best_restart hb hf.regular.ordered hf.regular.metric (past_lt hmn) (past_lt hsm) he x

theorem Coherent.chain (hf : Coherent f) (s : ℕ) (x : ℝ) :
    BackwardChain (restore f) s x (ancestor f s x) :=
  fun _ _ hsm hmn => (hf.consistent hsm hmn x).2

def Directed (f : History) := ∀ m x,
  Tendsto (fun n : ℕ => ancestor f m x n / (n:ℝ)) atTop (𝓝 (speed m f x))

theorem StationaryPast.directed (hh : StationaryPast P μ Q) (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ f ∂Q, Directed f := by
  have hd := backward_directions hp
  rw [← hh.fieldLaw.map_eq] at hd
  filter_upwards [hh.coherent hp,ae_of_ae_map hh.fieldLaw.aemeasurable hd] with f hw hv m x
  obtain ⟨d,hd⟩ := hv m x _ (hw.chain m x)
  unfold speed
  rwa [hd.limsup_eq]

theorem speed_mono (hf : Coherent f) (hd : Directed f) (m : ℕ) : Monotone (speed m f) :=
  fun x y hxy => le_of_tendsto_of_tendsto (hd m x) (hd m y) (.of_forall fun n =>
    div_le_div_of_nonneg_right (hf.monotone m n hxy) (Nat.cast_nonneg _))

variable [IsProbabilityMeasure μ]

/-- At equal lags, pairs of rightmost ancestors have the same joint law. -/
theorem StationaryPast.ancestor_law (hh : StationaryPast P μ Q)
    (hp : IsDirectedLandscapeLaw P) (m k : ℕ) (x y : ℝ) :
    IdentDistrib (fun f => (ancestor f m x (k+m),ancestor f m y (k+m)))
      (fun f => (ancestor f 0 x k,ancestor f 0 y k)) Q Q := by
  by_cases hk : 0 < k
  · have hmk : m < k+m := by omega
    have he : P.toMeasure.map (continuumLandscapeSlab (-((k+m:ℕ):ℝ)) (-m) (past_lt hmk)) =
        P.toMeasure.map (continuumLandscapeSlab (-k) (-((0:ℕ):ℝ)) (past_lt hk)) := by
      obtain ⟨σ,_,h⟩ := hp
      rw [h.1,h.1,scaleSheet_eq,scaleSheet_eq]
      simp only [Nat.cast_add,Nat.cast_zero]
      ring_nf
    have h₁ := hh.layer_law hmk
    rw [he] at h₁
    simp only [ancestor,dite_eq_left hmk,dite_eq_left hk]
    exact (h₁.identDistrib (hh.layer_law hk)).comp
      ((measurable_rightWinner x).prodMk (measurable_rightWinner y))
  · have hk' : k = 0 := by omega
    subst k
    simp only [ancestor,Nat.zero_add,lt_self_iff_false,dite_false]
    exact IdentDistrib.refl measurable_const.aemeasurable

theorem speed_rescale {u : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun k : ℕ => u k / (k:ℝ)) atTop (𝓝 a)) (m : ℕ) :
    Tendsto (fun k : ℕ => u k / ((k+m:ℕ):ℝ)) atTop (𝓝 a) := by
  have he := h.mul (tendsto_natCast_div_add_atTop (m:ℝ))
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h₁ : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [Nat.cast_add,← mul_div_assoc,div_mul_cancel₀ _ h₁.ne']

variable [IsProbabilityMeasure Q]

theorem StationaryPast.speed_law (hh : StationaryPast P μ Q)
    (hp : IsDirectedLandscapeLaw P) (m : ℕ) (x y : ℝ) :
    IdentDistrib (fun f => (speed m f x,speed m f y))
      (fun f => (speed 0 f x,speed 0 f y)) Q Q := by
  let X := fun (k : ℕ) (f : History) => (ancestor f m x (k+m) / ((k+m:ℕ):ℝ),
    ancestor f m y (k+m) / ((k+m:ℕ):ℝ))
  let Y := fun (k : ℕ) (f : History) => (ancestor f 0 x k / ((k+m:ℕ):ℝ),
    ancestor f 0 y k / ((k+m:ℕ):ℝ))
  have he (k : ℕ) : IdentDistrib (X k) (Y k) Q Q :=
    (hh.ancestor_law hp m k x y).comp
      ((measurable_fst.div_const (((k+m:ℕ):ℝ))).prodMk (measurable_snd.div_const _))
  have hm (n : ℕ) := ((measurable_speed n x).prodMk (measurable_speed n y)).aemeasurable (μ := Q)
  have hd := hh.directed hp
  have hX := tendstoInDistribution_of_ae_tendsto (l := atTop) (X := X)
    (fun k => (he k).aemeasurable_fst) (hm m) (hd.mono fun f hf =>
      ((hf m x).comp (tendsto_add_atTop_nat m)).prodMk_nhds
        ((hf m y).comp (tendsto_add_atTop_nat m)))
  have hY := tendstoInDistribution_of_ae_tendsto (l := atTop) (X := Y)
    (fun k => (he k).aemeasurable_snd) (hm 0) (hd.mono fun f hf =>
      (speed_rescale (hf 0 x) m).prodMk_nhds (speed_rescale (hf 0 y) m))
  refine ⟨hm m,hm 0,tendstoInDistribution_unique X hX
    ⟨fun k => (he k).aemeasurable_fst,hm 0,?_⟩⟩
  exact hY.tendsto.congr fun k => Subtype.ext (he k).map_eq.symm

/-- Lemma 4.3 at the time slice needed for Proposition 4.4. -/
theorem StationaryPast.speed_tails (hh : StationaryPast P μ Q) (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ f ∂Q, ∃ a b, a ≤ b ∧ (∀ᶠ x in atBot, speed 0 f x = a) ∧
      ∀ᶠ x in atTop, speed 0 f x = b := by
  refine stationary_speed_tails (g := ancestor) (D := speed)
    (fun n x => measurable_speed n x) (fun n x y => hh.speed_law hp n x y) ?_ ?_ ?_
  · filter_upwards [hh.coherent hp,hh.directed hp] with f hf hd
    exact speed_mono hf hd 0
  · exact (hh.directed hp).mono fun f h n x => h n x
  · filter_upwards [hh.coherent hp] with f hf s m hsm x y
    constructor
    · intro h
      filter_upwards [eventually_gt_atTop m] with n hn
      rw [(hf.consistent hsm hn x).1]
      exact hf.monotone m n h.le
    · intro h
      filter_upwards [eventually_gt_atTop m] with n hn
      rw [(hf.consistent hsm hn x).1]
      exact hf.monotone m n h.le

end Shocks
end
