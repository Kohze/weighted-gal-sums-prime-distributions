import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace ScaleAverage
open MeasureTheory Filter Set
open scoped Topology

/-- After taking the two marginals of the truncated integrals in Paper B,
a divergent drift forces the density and the bounded constant simultaneously. -/
theorem density_and_constant {g w : ℕ → ℝ} {d κ L C : ℝ}
    (hg : Tendsto g atTop (𝓝 L)) (hw : Tendsto w atTop atTop)
    (hc : Tendsto (fun n => d*g n + (d-κ)*w n) atTop (𝓝 C)) :
    d = κ ∧ C = κ*L := by
  have ha := (hc.sub (hg.const_mul d)).div_atTop hw
  have h0 : Tendsto (fun _ : ℕ => d-κ) atTop (𝓝 0) := by
    refine ha.congr' ?_
    filter_upwards [hw.eventually (eventually_gt_atTop 0)] with n hn
    simp only [add_sub_cancel_left, mul_div_cancel_right₀ _ hn.ne']
  have he : d-κ = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  have hk := sub_eq_zero.mp he
  refine ⟨hk, ?_⟩
  rw [hk] at hc
  simp only [sub_self, zero_mul, add_zero] at hc
  exact tendsto_nhds_unique hc (hg.const_mul κ)

/-- Both signs of the displacement and overlapping or disjoint intervals are allowed. -/
theorem boundary_identity {K : ℝ → ℝ} (h : Continuous K) (w M D : ℝ) :
    (∫ v in (w-M)..w, K (v-D) - K v) =
    (∫ v in (w-M-D)..(w-M), K v) - ∫ v in (w-D)..w, K v := by
  have hc : Continuous (fun v : ℝ => K (v-D)) := h.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _)
      (h.intervalIntegrable _ _), intervalIntegral.integral_comp_sub_right]
  exact intervalIntegral.integral_interval_sub_interval_comm
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

theorem one_endpoint {K : ℝ → ℝ} {A d D u : ℝ}
    (hA : 0 ≤ A) (hK : ∀ x, |K x| ≤ A/(1+|x|))
    (hd : 0 < d) (hu : d ≤ 1+|u|) (hD : 2*|D| ≤ d) :
    |∫ v in (u-D)..u, K v| ≤ (2*A/d)*|D| := by
  rw [← Real.norm_eq_abs, show |D| = |u-(u-D)| by ring_nf]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  have h₁ : v ≤ u+|D| := by
    apply hv.2.trans
    exact max_le (by linarith [neg_le_abs D]) (by linarith [abs_nonneg D])
  have h₂ : u-|D| ≤ v := by
    apply le_trans _ hv.1.le
    exact le_min (by linarith [le_abs_self D]) (by linarith [abs_nonneg D])
  have h₃ : |u| ≤ |v|+|D| := by
    apply abs_le.mpr
    constructor <;> linarith [neg_le_abs v, le_abs_self v]
  have h₄ : d ≤ 2*(1+|v|) := by linarith
  rw [Real.norm_eq_abs]
  apply (hK v).trans
  rw [div_le_div_iff₀ (by positivity) hd]
  nlinarith [mul_le_mul_of_nonneg_left h₄ hA]

theorem boundary_estimate {K : ℝ → ℝ} (h : Continuous K)
    {A w M D : ℝ} (hA : 0 ≤ A) (hK : ∀ x, |K x| ≤ A/(1+|x|))
    (hD : 2*|D| ≤ 1+min |w| |w-M|) :
    |∫ v in (w-M)..w, K (v-D) - K v| ≤ 4*A*|D|/(1+min |w| |w-M|) := by
  let d := 1+min |w| |w-M|
  have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one
    (le_min (abs_nonneg _) (abs_nonneg _))
  have hr : d ≤ 1+|w| := by exact add_le_add_right (min_le_left _ _) _
  have hl : d ≤ 1+|w-M| := by exact add_le_add_right (min_le_right _ _) _
  rw [boundary_identity h]
  refine (abs_sub _ _).trans ((add_le_add (one_endpoint hA hK hd hl hD)
    (one_endpoint hA hK hd hr hD)).trans (le_of_eq ?_))
  unfold d
  ring

#print axioms density_and_constant
#print axioms boundary_identity
#print axioms one_endpoint
#print axioms boundary_estimate
end ScaleAverage
