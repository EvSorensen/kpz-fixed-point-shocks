import StationaryHorizon.EveryRay
import StationaryHorizon.Flip

open MeasureTheory ProbabilityTheory PathLaws.DL PathLaws.DL.Draft
open StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

/-- Values at integer slices suffice for the direction theorem. The
intermediate value is required to maximize the composition of the two
landscape segments. The argument adapts RayEvent.direction_exists. -/
theorem discrete_direction {g : LandscapeField} (h : RayEvent g)
    (p : SpaceTimePoint) (f : ℕ → ℝ)
    (hf : ∀ m n : ℕ, p.2 < m → m < n → f m ∈ seamSet g p (f n,n) m)
    (hl : ∀ m : ℕ, p.2 < m → Tendsto (fun d => signedRay g d .right .left p m) atTop atTop)
    (hr : ∀ m : ℕ, p.2 < m → Tendsto (fun d => signedRay g d .right .right p m) atBot atBot) :
    ∃ d, Tendsto (fun n : ℕ => f n / (n:ℝ)) atTop (𝓝 d) := by
  let A := {d : ℝ | ∃ᶠ n : ℕ in atTop, signedRay g d .right .left p n ≤ f n}
  have lower {d : ℝ} (hd : d ∈ A) {m : ℕ} (ht : p.2 < m) :
      signedRay g d .right .left p m ≤ f m := by
    obtain ⟨n,hn,hmn⟩ := (Frequently.and_eventually hd (eventually_gt_atTop m)).exists
    have hmn' : (m:ℝ) < n := by exact_mod_cast hmn
    exact h.regular.seam_order (S := .left) ht hmn' hn (h.consistent d .right .left ht hmn').1
      (hf m n ht hmn)
  have upper {d : ℝ} (hd : d ∉ A) {m : ℕ} (ht : p.2 < m) :
      f m ≤ signedRay g d .right .right p m := by
    have he : ∀ᶠ n : ℕ in atTop, ¬ signedRay g d .right .left p n ≤ f n :=
      not_frequently.mp hd
    obtain ⟨n,hn,hmn⟩ := (he.and (eventually_gt_atTop m)).exists
    have hmn' : (m:ℝ) < n := by exact_mod_cast hmn
    have hpn := ht.trans hmn'
    have hw : signedRay g d .right .left p n ≤ signedRay g d .right .right p n :=
      (h.extreme d .right .left hpn).2 _ (h.extreme d .right .right hpn).1
    exact h.regular.seam_order (S := .right) ht hmn' ((lt_of_not_ge hn).le.trans hw)
      (h.consistent d .right .right ht hmn').1 (hf m n ht hmn)
  obtain ⟨m,hm⟩ := exists_nat_gt p.2
  obtain ⟨b,hb⟩ := ((hr m hm).eventually (eventually_lt_atBot (f m))).exists
  have hn : A.Nonempty := ⟨b,by_contra fun hw => hb.not_ge (upper hw hm)⟩
  obtain ⟨c,hc⟩ := eventually_atTop.mp ((hl m hm).eventually (eventually_gt_atTop (f m)))
  have ha : BddAbove A := ⟨c,fun d hd => le_of_not_ge fun hw => (hc d hw).not_ge (lower hd hm)⟩
  have hp : ∀ᶠ n : ℕ in atTop, p.2 < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  refine ⟨sSup A,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha'
    obtain ⟨d,hd,had⟩ := exists_lt_of_lt_csSup hn ha'
    have hv := (h.signed_geodesic d .right .left p).1.2.comp tendsto_natCast_atTop_atTop
    filter_upwards [hv.eventually (lt_mem_nhds had),hp] with n h₁ h₂
    exact lt_of_lt_of_le h₁ (div_le_div_of_nonneg_right (lower hd h₂) (Nat.cast_nonneg _))
  · intro b hb'
    obtain ⟨d,hd,hdb⟩ := exists_between hb'
    have hn' : d ∉ A := fun he => hd.not_ge (le_csSup ha he)
    have hv := (h.signed_geodesic d .right .right p).1.2.comp tendsto_natCast_atTop_atTop
    filter_upwards [hv.eventually (gt_mem_nhds hdb),hp] with n h₁ h₂
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (upper hn' h₂) (Nat.cast_nonneg _)) h₁

def BackwardChain (g : LandscapeField) (s : ℕ) (x : ℝ) (f : ℕ → ℝ) :=
  ∀ m n : ℕ, s < m → m < n →
    landscapeValue g (f n) (-n) (f m) (-m) + landscapeValue g (f m) (-m) x (-s) =
      landscapeValue g (f n) (-n) x (-s)

/-- Every backward chain of maximizing segments through the negative
integer time slices has a finite speed. The exceptional null set is
independent of the endpoint and the choice of chain. -/
theorem backward_directions {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ s x f, BackwardChain g s x f →
      ∃ d, Tendsto (fun n : ℕ => f n / (n:ℝ)) atTop (𝓝 d) := by
  have hr := ray_event hp
  have hl := all_direction_limits hp
  obtain ⟨σ,hσ,h⟩ := hp
  have hflip : P.toMeasure.map flipField = P.toMeasure := congrArg ProbabilityMeasure.toMeasure
    (flip_law hσ h)
  rw [← hflip] at hr hl
  filter_upwards [ae_of_ae_map flipField.measurable.aemeasurable hr,
    ae_of_ae_map flipField.measurable.aemeasurable hl] with g hw hv s x f hf
  let p : SpaceTimePoint := (-x,s)
  have hs (m n : ℕ) (hm : p.2 < m) (hn : m < n) :
      -f m ∈ seamSet (flipField g) p (-f n,n) m := by
    have h₁ : (s:ℝ) < m := hm
    have h₂ : (m:ℝ) < n := by exact_mod_cast hn
    simp only [seamSet,mem_ofPred_eq,p,flip_value g h₁,flip_value g h₂,
      flip_value g (h₁.trans h₂),neg_neg]
    rw [add_comm]
    exact hf m n (by exact_mod_cast h₁) hn
  obtain ⟨d,hd⟩ := discrete_direction hw p (fun n => -f n) hs
    (fun m hm => (hv p m hm .right .left).1)
    (fun m hm => (hv p m hm .right .right).2)
  exact ⟨-d,by simpa only [neg_div,neg_neg] using hd.neg⟩

end Shocks
end
