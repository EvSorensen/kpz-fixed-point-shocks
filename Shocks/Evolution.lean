import Shocks.Topology
import Shocks.Interfaces

open Set Filter Topology StationaryHorizon

noncomputable section
namespace Shocks

variable {L : Field} {C s t : ℝ}

private theorem zeroData : IsUC (fun _ => ((0 : ℝ) : EReal)) := by
  refine ⟨continuous_const.upperSemicontinuous,⟨1,1,one_pos,one_pos,fun x => ?_⟩,
    ⟨0,EReal.bot_lt_coe _⟩⟩
  exact EReal.coe_le_coe_iff.mpr (by positivity)

/-- Move the entire initial profile into the kernel. This leaves a flat
initial path to which the compact maximum theorem applies. -/
private theorem flat_exit (f K : ℝ → ℝ) {x : ℝ}
    (h : IsExitPoint (fun _ => ((0 : ℝ) : EReal)) (fun u => f u + K u) x) :
    IsExitPoint (fun u => (f u : EReal)) K x ∧
    kpzValue (fun u => (f u : EReal)) K =
      kpzValue (fun _ => ((0 : ℝ) : EReal)) (fun u => f u + K u) := by
  obtain ⟨z,hz,hv,hu⟩ := value_at_exit h
  have he : (0 : ℝ) = z := EReal.coe_eq_coe_iff.mp hz
  subst z
  have hx : IsExitPoint (fun u => (f u : EReal)) K x := by
    refine ⟨f x,rfl,fun u v hle => ?_⟩
    have hh := hu u 0 le_rfl
    linarith [EReal.coe_le_coe_iff.mp hle]
  obtain ⟨w,hw,hv',_⟩ := value_at_exit hx
  have he' : f x = w := EReal.coe_eq_coe_iff.mp hw
  exact ⟨hx, by rw [hv',hv,he',zero_add]⟩

/-- On a compact family of observation points the flow is continuous.
The initial data are allowed to vary jointly with the observation point. -/
theorem compact_flow {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hst : s < t) (f : ι → ℝ → ℝ) (y : ι → ℝ) (hy : Continuous y)
    (hf : Continuous (fun p : ι × ℝ => f p.1 p.2))
    (hu : ∀ a : ℝ, 0 < a → ∃ B, ∀ i x, f i x - a*x^2 ≤ B) :
    Continuous (fun i => flow L s t (f i) (y i)) ∧
      ∀ i, ∃ x, IsExitPoint (fun u => (f i u : EReal)) (fun u => L u s (y i) t) x := by
  let D := t-s
  have hd : 0 < D := sub_pos.mpr hst
  obtain ⟨r,hr⟩ := (isCompact_range hy.abs).bddAbove
  obtain ⟨A,hA⟩ := hL.kernel_upper (s := s) hd hd r
  let c := (1/(2*D))/2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB⟩ := hu c hc
  let K (i : ι) (x : ℝ) := f i x + L x s (y i) t
  have hk (i : ι) (x : ℝ) : K i x ≤ A+B + 1*|x| - c*x^2 := by
    have ha := hA x (y i) t le_rfl le_rfl (hr (mem_range_self i))
    dsimp [K]
    have he : 1/(2*D) = c+c := by unfold c; ring
    rw [he,add_mul] at ha
    linarith [hB i x]
  have hK : Continuous (fun p : ι × ℝ => K p.1 p.2) := by
    refine hf.add ?_
    exact hl.comp_continuous ((continuous_const.prodMk (hy.comp continuous_fst)).prodMk
      continuous_snd) (fun _ => hst)
  obtain ⟨hm,he⟩ := zeroData.continuous_max zero_le_one hc hk hK
  constructor
  · apply hm.congr
    intro i
    obtain ⟨x,hx⟩ := he i
    exact (flat_exit (f i) (fun u => L u s (y i) t) hx).2.symm
  · intro i
    obtain ⟨x,hx⟩ := he i
    exact ⟨x,(flat_exit (f i) (fun u => L u s (y i) t) hx).1⟩

theorem flow_regular (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hst : s < t) (p : CFP) :
    Continuous (flow L s t (path p)) ∧ Maximizes L s t (path p) := by
  have h (y : ℝ) : ContinuousAt (flow L s t (path p)) y ∧
      ∃ x, IsExitPoint (fun u => (path p u : EReal)) (fun u => L u s y t) x := by
    let I := Icc (y-1) (y+1)
    have hi : I ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
    let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    have hm := compact_flow hL hl hst (fun _ : I => path p) Subtype.val
      continuous_subtype_val ((path p).continuous.comp continuous_snd)
      (fun a ha => by
        obtain ⟨B,hB⟩ := path_admissible p a ha
        exact ⟨B,fun _ => hB⟩)
    have hc : ContinuousOn (flow L s t (path p)) I :=
      continuousOn_iff_continuous_domRestrict.mpr hm.1
    exact ⟨hc.continuousAt hi,hm.2 ⟨y,mem_of_mem_nhds hi⟩⟩
  exact ⟨continuous_iff_continuousAt.mpr fun y => (h y).1, fun y => (h y).2⟩

private theorem abs_quad {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |x| ≤ b*x^2 + 1/(4*b) := by
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  have hs := sq_nonneg (2*b*|x|-1)
  rw [sub_sq,mul_pow,sq_abs] at hs
  linarith

/-- A uniform parabolic bound on the inputs gives one on the outputs,
for each prescribed positive penalty. -/
theorem flow_bound {ι : Type*} (hL : GlobalParabolicBound L C)
    (hst : s < t) (f : ι → ℝ → ℝ)
    (hm : ∀ i, Maximizes L s t (f i))
    (hu : ∀ b : ℝ, 0 < b → ∃ B, ∀ i x, f i x - b*x^2 ≤ B)
    (a : ℝ) (ha : 0 < a) : ∃ B, ∀ i y, flow L s t (f i) y - a*y^2 ≤ B := by
  have hd : 0 < t-s := sub_pos.mpr hst
  let b := min (a/5) ((1/(t-s))/4)
  have hb : 0 < b := by unfold b; positivity
  have h₁ : 5*b ≤ a := by linarith [show b ≤ a/5 from min_le_left _ _]
  have h₂ : 4*b ≤ 1/(t-s) := by linarith [show b ≤ (1/(t-s))/4 from min_le_right _ _]
  obtain ⟨B,hB⟩ := hu b hb
  obtain ⟨A,_,hA⟩ := hL.sublinear (s := s) hd hd one_pos
  refine ⟨B+A+2*(1/(4*b)),fun i y => ?_⟩
  obtain ⟨x,hx⟩ := ((hm i).spec y).1
  rw [← hx]
  have hK := (abs_le.mp (hA x y t le_rfl le_rfl)).2
  have hxy : x^2 ≤ 2*(x-y)^2+2*y^2 := by nlinarith [sq_nonneg (x-2*y)]
  have he : (x-y)^2/(t-s) = 1/(t-s)*(x-y)^2 := by ring
  rw [he] at hK
  linarith only [hB i x,hK,abs_quad hb x,abs_quad hb y,
    mul_le_mul_of_nonneg_left hxy hb.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg y),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (x-y))]

theorem flow_admissible (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hst : s < t) (p : CFP) : Admissible (flow L s t (path p)) := by
  intro a ha
  obtain ⟨B,hB⟩ := flow_bound hL hst (fun _ : Unit => path p)
    (fun _ => (flow_regular hL hl hst p).2)
    (fun b hb => by
      obtain ⟨M,hM⟩ := path_admissible p b hb
      exact ⟨M,fun _ => hM⟩) a ha
  exact ⟨B,hB ()⟩

def evolveProfile (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hst : s < t) (p : CFP) : CFP :=
  pack ⟨_,(flow_regular hL hl hst p).1⟩ (flow_admissible hL hl hst p)

/-- Control the envelopes uniformly on a compact parameter space by projecting
to a single graph coordinate with smaller weight. -/
theorem compact_bounds {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {v : ι → CFP} (hv : Continuous v) (a : ℝ) (ha : 0 < a) :
    ∃ B, ∀ i x, path (v i) x - a*x^2 ≤ B := by
  obtain ⟨n,hn⟩ := small_weight ha
  have hc : Continuous (fun i => (v i).val.2 n) :=
    (continuous_apply n).comp (continuous_subtype_val.comp hv).snd
  obtain ⟨B,hB⟩ := (isCompact_range hc).bddAbove
  refine ⟨B,fun i x => ?_⟩
  have hu := (path_admissible (v i)).le_cap (weight_pos n) x
  have he : cap (path (v i)) (weight n) = (v i).val.2 n := (v i).property.2 n
  have hi : (v i).val.2 n ≤ B := hB (mem_range_self i)
  linarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg x)]

private theorem compact_test {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    {F : X → ℝ} (h : ∀ K : Set X, IsCompact K → Continuous (fun i : K => F i.val)) :
    Continuous F := by
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  let K := insert p (range u)
  have hk : IsCompact K := hu.isCompact_insert_range
  let w : ℕ → K := fun n => ⟨u n, Or.inr (mem_range_self n)⟩
  let q : K := ⟨p, Or.inl rfl⟩
  have hw : Tendsto w atTop (𝓝 q) := tendsto_subtype_rng.mpr hu
  exact ((h K hk).tendsto q).comp hw

private theorem continuous_family {ι : Type*} [TopologicalSpace ι] {v : ι → CFP}
    (hv : Continuous v) : Continuous (fun z : ι × ℝ => path (v z.1) z.2) :=
  continuous_eval.comp (((continuous_path.comp hv).comp continuous_fst).prodMk continuous_snd)

theorem continuous_flow (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hst : s < t) :
    Continuous (fun z : CFP × ℝ => flow L s t (path z.1) z.2) := by
  apply compact_test
  intro K hk
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let v : K → CFP := fun i => i.val.1
  let y : K → ℝ := fun i => i.val.2
  have hv : Continuous v := continuous_subtype_val.fst
  have hy : Continuous y := continuous_subtype_val.snd
  exact (compact_flow hL hl hst (fun i => path (v i)) y hy
    (continuous_family hv) (compact_bounds hv)).1

/-- Proposition C.5 for every fixed landscape satisfying the regularity hypotheses. -/
theorem continuous_evolveProfile (hL : GlobalParabolicBound L C) (hl : SliceContinuous L s)
    (hst : s < t) : Continuous (evolveProfile hL hl hst) := by
  have hc : Continuous (path ∘ evolveProfile hL hl hst) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_flow hL hl hst)
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  apply tendsto_iff_bounds.mpr
  refine ⟨(hc.tendsto p).comp hu,?_⟩
  exact flow_bound hL hst (fun i => path (u i))
    (fun i => (flow_regular hL hl hst (u i)).2) (uniform_bound hu)

end Shocks
