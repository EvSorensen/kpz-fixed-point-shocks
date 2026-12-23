import Shocks.WienerTilt
import Shocks.UniformScale

/-! A triangular integral identity for the exponential weight at a record. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0} {a r k : ℝ}

theorem weight_tail (T : ℝ≥0) (ha : 0 ≤ a) (hk : k ≤ r) :
    tiltWeight T a (2*k-r) +
      (∫⁻ x in Ioo k r, ENNReal.ofReal (2*a) * tiltWeight T a (2*x-r)) =
        tiltWeight T a r := by
  let f := fun x : ℝ => exp (a*(2*x-r) - a^2*(T:ℝ)/2)
  let g := fun x => 2*a * f x
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    unfold g f
    convert (((((hasDerivAt_id' x).const_mul 2).sub_const r).const_mul a).sub_const
      (a^2*(T:ℝ)/2)).exp using 1
    ring
  have hc : Continuous g := by unfold g f; fun_prop
  have hi : IntegrableOn g (Ioo k r) volume := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ x ∂volume.restrict (Ioo k r), 0 ≤ g x :=
    ae_of_all _ fun x => mul_nonneg (by positivity) (exp_pos _).le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := k) (b := r)
    (fun z _ => hd z) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hk,← setIntegral_congr_set Ioo_ae_eq_Ioc] at he
  have hnonneg : 0 ≤ f r - f k := by
    unfold f
    apply sub_nonneg.mpr
    gcongr
  have hx (x : ℝ) : ENNReal.ofReal (2*a) * tiltWeight T a (2*x-r) = ENNReal.ofReal (g x) :=
    (ENNReal.ofReal_mul (by positivity : 0 ≤ 2*a)).symm
  simp_rw [hx]
  change ENNReal.ofReal (f k) + _ = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,he,
    ← ENNReal.ofReal_add (exp_pos _).le hnonneg,add_sub_cancel]
  simp only [f,tiltWeight,show 2*r-r = r by ring]

theorem record_subst (r : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo (-r) r, F x) =
      ∫⁻ h in Ioo 0 r, ENNReal.ofReal 2 * F (2*h-r) := by
  have hd (x : ℝ) (_ : x ∈ Ioo 0 r) :
      HasDerivWithinAt (fun y => 2*y-r) 2 (Ioo 0 r) x := by
    simpa using (((hasDerivAt_id' x).const_mul 2).sub_const r).hasDerivWithinAt (s := Ioo 0 r)
  have hi : InjOn (fun x => 2*x-r) (Ioo 0 r) := fun _ _ _ _ h => by linarith
  have he : (fun x => 2*x-r) '' Ioo 0 r = Ioo (-r) r := by
    ext x
    constructor
    · rintro ⟨y,⟨h,h'⟩,rfl⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨h,h'⟩
      exact ⟨(x+r)/2,⟨by linarith,by linarith⟩,by ring⟩
  simpa only [he,abs_of_pos (by norm_num : (0:ℝ)<2)] using
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi F

theorem triangle_integral {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    (∫⁻ x in Ioo 0 r, (∫⁻ y in Ioo 0 x, f y) * g x) =
      ∫⁻ y in Ioo 0 r, f y * ∫⁻ x in Ioo y r, g x := by
  classical
  let K := fun x y => if y < x then f y * g x else 0
  have hm : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hf.comp measurable_snd).mul (hg.comp measurable_fst)) measurable_const
  have h₁ : (∫⁻ x in Ioo 0 r, (∫⁻ y in Ioo 0 x, f y) * g x) =
      ∫⁻ x in Ioo 0 r, ∫⁻ y in Ioo 0 r, K x y := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have he : Iio x ∩ Ioo 0 r = Ioo 0 x := by
      ext y
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hx.2⟩⟩
    change _ = ∫⁻ y in Ioo 0 r, (Iio x).indicator (fun y => f y * g x) y
    rw [setLIntegral_indicator measurableSet_Iio,he,lintegral_mul_const _ hf]
  rw [h₁,lintegral_lintegral_swap hm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have he : Ioi y ∩ Ioo 0 r = Ioo y r := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hy.1.trans h.1,h.2⟩⟩
  change (∫⁻ x in Ioo 0 r, (Ioi y).indicator (fun x => f y * g x) x) = _
  rw [setLIntegral_indicator measurableSet_Ioi,he,lintegral_const_mul _ hg]

theorem record_balance (T : ℝ≥0) (ha : 0 ≤ a) (r : ℝ) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ k in Ioo 0 r, F k * tiltWeight T a r) =
      ∫⁻ h in Ioo 0 r, (F h + ENNReal.ofReal (2*a) * ∫⁻ k in Ioo 0 h, F k) *
        tiltWeight T a (2*h-r) := by
  let g := fun x : ℝ => ENNReal.ofReal (2*a) * tiltWeight T a (2*x-r)
  have hw : Measurable (fun x : ℝ => tiltWeight T a (2*x-r)) :=
    (measurable_tiltWeight T a).comp (by fun_prop)
  have hg : Measurable g := measurable_const.mul hw
  have he (x : ℝ) :
      (F x + ENNReal.ofReal (2*a) * ∫⁻ k in Ioo 0 x, F k) * tiltWeight T a (2*x-r) =
      F x * tiltWeight T a (2*x-r) + (∫⁻ k in Ioo 0 x, F k) * g x := by unfold g; ring
  simp_rw [he]
  rw [lintegral_add_left (show Measurable (fun x : ℝ => F x * tiltWeight T a (2*x-r))
      from hf.mul hw),triangle_integral hf hg,← lintegral_add_left (show Measurable
        (fun x : ℝ => F x * tiltWeight T a (2*x-r)) from hf.mul hw)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro k hk
  dsimp only [g]
  rw [← mul_add,weight_tail T ha hk.2.le]

theorem driver_balance (T : ℝ≥0) (ha : 0 ≤ a) (r : ℝ) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    driverMean (fun p => F ((r+p.1)/2) * tiltWeight T a r) r =
      driverMean (fun p => (F ((r+p.1)/2) +
        ENNReal.ofReal (2*a) * ∫⁻ k in Ioo 0 ((r+p.1)/2), F k) * tiltWeight T a p.1) r := by
  unfold driverMean
  congr 1
  rw [record_subst,record_subst r (fun x => (F ((r+x)/2) +
    ENNReal.ofReal (2*a) * ∫⁻ k in Ioo 0 ((r+x)/2), F k) * tiltWeight T a x)]
  simp only [show ∀ h : ℝ, (r + (2*h-r))/2 = h from fun h => by ring]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,record_balance T ha r hf]

end Shocks
end
