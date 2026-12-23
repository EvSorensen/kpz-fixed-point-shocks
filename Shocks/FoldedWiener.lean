import Shocks.RecordRecovery
import Shocks.StoppedDriver
import Shocks.RecordBalance

/-! Exact decomposition of a Brownian path weighted by the exponential
of its terminal Pitman height. The second term integrates over records
of a Brownian motion with constant drift. -/

open MeasureTheory ProbabilityTheory PathLaws StationaryHorizon Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace Shocks

variable {T : ℝ≥0} {a : ℝ} {H : WienerPath × ℝ → ℝ≥0∞}

def integrateRecords (a : ℝ) (H : WienerPath × ℝ → ℝ≥0∞)
    (p : WienerPath × ℝ) : ℝ≥0∞ :=
  H p + ENNReal.ofReal (2*a) * ∫⁻ k in Ioo 0 p.2, H (p.1,k)

theorem measurable_integrateRecords (a : ℝ) (hh : Measurable H) :
    Measurable (integrateRecords a H) := by
  let A := {p : (WienerPath × ℝ) × ℝ | p.2 ∈ Ioo 0 p.1.2}
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst.snd)
  have hm : Measurable (A.indicator (fun p => H (p.1.1,p.2))) :=
    (hh.comp (measurable_fst.fst.prodMk measurable_snd)).indicator ha
  have he (p : WienerPath × ℝ) :
      (∫⁻ k, A.indicator (fun q => H (q.1.1,q.2)) (p,k)) = ∫⁻ k in Ioo 0 p.2, H (p.1,k) :=
    lintegral_indicator (s := Ioo 0 p.2) measurableSet_Ioo (fun k => H (p.1,k))
  have hi := hm.lintegral_prod_right' (ν := volume)
  simp_rw [he] at hi
  exact hh.add (measurable_const.mul hi)

def pitmanRecord (T : ℝ≥0) (w : WienerPath) := (stopAt T (pitmanPath w),recordValue w T)

theorem measurable_pitmanRecord (T : ℝ≥0) : Measurable (pitmanRecord T) :=
  ((stopAt_measurable T).comp continuous_pitmanPath.measurable).prodMk
    (recordValue_continuous.measurable.comp (measurable_id.prodMk measurable_const))

theorem pitman_record_balance (ht : 0 < T) (ha : 0 ≤ a) (hh : Measurable H) :
    (∫⁻ w, H (pitmanRecord T w) * tiltWeight T a (pitmanPath w T) ∂wiener) =
      ∫⁻ w, integrateRecords a H (pitmanRecord T w) * tiltWeight T a (w T) ∂wiener := by
  let Z := fun p : WienerPath × ℝ => (p.1,(p.1 T + p.2)/2)
  have hm : Measurable Z := measurable_fst.prodMk
    ((((ContinuousMap.measurable_eval _).comp measurable_fst).add measurable_snd).div_const _)
  let F := fun p : WienerPath × ℝ => H (Z p) * tiltWeight T a (p.1 T)
  let G := fun p : WienerPath × ℝ => integrateRecords a H (Z p) * tiltWeight T a p.2
  have hf : Measurable F := (hh.comp hm).mul
    ((measurable_tiltWeight T a).comp ((ContinuousMap.measurable_eval _).comp measurable_fst))
  have hg : Measurable G := ((measurable_integrateRecords a hh).comp hm).mul
    ((measurable_tiltWeight T a).comp measurable_snd)
  have he (w : WienerPath) : stopAt T (pitmanPath w) T = pitmanPath w T := stopAt_before _ _ (le_refl T)
  have hz (w : WienerPath) : Z (stopAt T (pitmanPath w), w T) = pitmanRecord T w := by
    simp only [Z,he,pitmanRecord]
    change (_, (2 * recordValue w T - w T + w T)/2) = _
    congr 1
    ring
  have h₁ := pitman_driver_integral ht hf
  have h₂ := pitman_driver_integral ht hg
  simp only [F,hz,he] at h₁
  simp only [G,hz] at h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply lintegral_congr
  intro w
  simp only [Z,he,integrateRecords]
  exact driver_balance T ha (pitmanPath w T)
    (show Measurable (fun k => H (stopAt T (pitmanPath w),k)) from hh.comp measurable_prodMk_left)

theorem pitman_record_tilt (ht : 0 < T) (ha : 0 ≤ a) (hh : Measurable H) :
    (∫⁻ w, H (pitmanRecord T w) * tiltWeight T a (pitmanPath w T) ∂wiener) =
      ∫⁻ w, integrateRecords a H (pitmanRecord T (slopePath a w)) ∂wiener := by
  have hm : Measurable (fun w => integrateRecords a H (pitmanRecord T w)) :=
    (measurable_integrateRecords a hh).comp (measurable_pitmanRecord T)
  rw [pitman_record_balance ht ha hh, wiener_tilt_integral ht a hm]
  intro w v he
  have hr : recordValue w T = recordValue v T := congrArg sSup he.image_eq
  rw [pitmanRecord,pitmanRecord,stopAt_congr (pitman_congr _ _ he),hr]

theorem folded_wiener_identity (ht : 0 < T) (ha : 0 ≤ a) {F : WienerPath → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ w, F (stopAt T w) * tiltWeight T a (pitmanPath w T) ∂wiener) =
      ∫⁻ w, F (stopAt T (slopePath a w)) + ENNReal.ofReal (2*a) *
        ∫⁻ k in Ioo 0 (recordValue (slopePath a w) T),
          F (stopAt T (foldRecord k (slopePath a w))) ∂volume ∂wiener := by
  have hm : Measurable (fun p => F (recoverAt T p)) := hf.comp (measurable_recoverAt T)
  have he := pitman_record_tilt ht ha hm
  simp only [pitmanRecord,integrateRecords,recoverAt_record] at he
  refine he.trans ?_
  apply lintegral_congr_ae
  have hw : ∀ᵐ w ∂wiener, w 0 = 0 := DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  filter_upwards [hw] with w hw
  congr 2
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro k hk
  have hk' : slopePath a w 0 ≤ k := by simpa [slopePath,hw] using hk.1.le
  dsimp only
  rw [recoverAt_fold _ _ hk' hk.2.le]

end Shocks
end
