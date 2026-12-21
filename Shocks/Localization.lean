import Shocks.Evolution

open StationaryHorizon Filter Set Topology

noncomputable section
namespace Shocks

variable {L : Field} {C s t : ℝ}

/-- A common cutoff for an arbitrary compact family of input profiles and
a compact set of space-time observations strictly after the initial time. -/
theorem compact_cutoff (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    {A : Set CFP} (ha : IsCompact A) {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    (ht : ∀ w ∈ K, s < w.2) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ A, ∀ w ∈ K, ∀ z,
      path p z + L z s w.1 w.2 = flow L s w.2 (path p) w.1 → |z| ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp ha
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨v,hv,hmax⟩ := hk.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨r,hr⟩ := (hk.image continuous_fst.abs).bddAbove
  have hd := sub_pos.mpr (ht u hu)
  have hD := sub_pos.mpr (ht v hv)
  obtain ⟨B,hB⟩ := hL.kernel_upper (s := s) hd hD r
  let c := (1/(2*(v.2-s)))/3
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨D,hb⟩ := compact_bounds (v := fun i : A => i.val) continuous_subtype_val c hc
  have hf : Continuous (fun i : A => path i.val 0) :=
    (continuous_eval_const 0).comp (continuous_path.comp continuous_subtype_val)
  have hg : Continuous (fun w : K => L 0 s w.val.1 w.val.2) :=
    hl.comp_continuous ((continuous_subtype_val.snd.prodMk
      continuous_subtype_val.fst).prodMk continuous_const) (fun w => ht _ w.2)
  obtain ⟨a,ha'⟩ := (isCompact_range hf).bddBelow
  obtain ⟨b,hb'⟩ := (isCompact_range hg).bddBelow
  obtain ⟨R,hR,hlarge⟩ := localize (show c < 2*c by linarith)
    (B+D+1/(4*c)) (a+b)
  refine ⟨R+1,by positivity,fun p hp w hw z hz => ?_⟩
  by_contra! hout
  have hh := hB z w.1 w.2 (by have hm : u.2 ≤ w.2 := hmin hw; linarith)
    (by have hm : w.2 ≤ v.2 := hmax hw; linarith) (hr (mem_image_of_mem _ hw))
  have h₁ : path p z - c*z^2 ≤ D := hb ⟨p,hp⟩ z
  have h₂ : a ≤ path p 0 := ha' (mem_range_self (⟨p,hp⟩ : A))
  have h₃ : b ≤ L 0 s w.1 w.2 := hb' (mem_range_self (⟨w,hw⟩ : K))
  have h₄ := ((flow_regular hL hl (ht w hw) p).2.spec w.1).2 0
  have hz' : |z| ≤ c*z^2 + 1/(4*c) := by
    rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (2*c*|z|-1)
    rw [sub_sq,mul_pow,sq_abs] at hs
    linarith
  rw [show 1/(2*(v.2-s)) = 3*c by unfold c; ring] at hh
  linarith only [hh,h₁,h₂,h₃,h₄,hz,hz',hlarge z (by linarith)]

theorem lemma_C_2 (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    {u : ℕ → CFP} {p : CFP} (hu : Tendsto u atTop (𝓝 p))
    {K : Set (ℝ × ℝ)} (hk : IsCompact K) (ht : ∀ w ∈ K, s < w.2) :
    ∃ R : ℝ, 0 < R ∧ ∀ q ∈ insert p (range u), ∀ w ∈ K,
      flow L s w.2 (path q) w.1 =
        sSup ((fun z => path q z + L z s w.1 w.2) '' Icc (-R) R) := by
  obtain ⟨R,hR,hr⟩ := compact_cutoff hL hl hu.isCompact_insert_range hk ht
  refine ⟨R,hR,fun q hq w hw => ?_⟩
  obtain ⟨⟨z,hz⟩,hb⟩ := (flow_regular hL hl (ht w hw) q).2.spec w.1
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨z,abs_le.mp (hr q hq w hw z hz),hz⟩,?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact hb y

theorem lemma_C_3 (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s) (hst : s < t)
    {u : ℕ → CFP} {p : CFP} (hu : Tendsto u atTop (𝓝 p)) {a : ℝ} (ha : 0 < a) :
    ∃ B, ∀ q ∈ insert p (range u), ∀ x,
      flow L s t (path q) x - a*x^2 ≤ B := by
  let A := insert p (range u)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hu.isCompact_insert_range
  obtain ⟨B,hb⟩ := flow_bound hL hst (fun q : A => path q.val)
    (fun q => (flow_regular hL hl hst q.val).2) (compact_bounds continuous_subtype_val) a ha
  exact ⟨B,fun q hq => hb ⟨q,hq⟩⟩

end Shocks
end
