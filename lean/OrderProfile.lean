import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace OrderProfile
open Filter Real
open scoped Topology

def loss (d : ℝ) := d - 1 - log d
def dual (d t : ℝ) := d*(t-1) - log t

theorem stability {d : ℝ} (hd : 0 < d) : (√d - 1)^2 ≤ loss d := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd)
  rw [Real.log_sqrt hd.le] at h
  unfold loss
  nlinarith [Real.sq_sqrt hd.le]

theorem loss_nonneg {d : ℝ} (hd : 0 < d) : 0 ≤ loss d :=
  (sq_nonneg _).trans (stability hd)

theorem loss_eq_zero {d : ℝ} (hd : 0 < d) : loss d = 0 ↔ d = 1 := by
  constructor
  · intro h
    have h1 := stability hd
    rw [h] at h1
    have h2 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    have h3 : √d = 1 := sub_eq_zero.mp h2
    simpa only [h3, one_pow] using (Real.sq_sqrt hd.le).symm
  · rintro rfl
    simp [loss]

theorem dual_difference {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    dual d t + loss d = loss (d*t) := by
  unfold dual loss
  rw [Real.log_mul hd.ne' ht.ne']
  ring

theorem best_parameter {d : ℝ} (hd : 0 < d) :
    IsLeast (dual d '' Set.Ioi (0 : ℝ)) (-loss d) := by
  constructor
  · refine ⟨d⁻¹, inv_pos.mpr hd, ?_⟩
    have h := dual_difference hd (inv_pos.mpr hd)
    rw [mul_inv_cancel₀ hd.ne', (loss_eq_zero zero_lt_one).mpr rfl] at h
    linarith
  · rintro _ ⟨t, ht, rfl⟩
    have h : 0 < t := ht
    linarith [dual_difference hd h, loss_nonneg (mul_pos hd h)]

theorem only_parameter {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    dual d t = -loss d ↔ t = d⁻¹ := by
  have h := dual_difference hd ht
  constructor
  · intro eq
    have h1 := (loss_eq_zero (mul_pos hd ht)).mp (by linarith)
    exact mul_left_cancel₀ hd.ne' (h1.trans (mul_inv_cancel₀ hd.ne').symm)
  · rintro rfl
    rw [mul_inv_cancel₀ hd.ne', (loss_eq_zero zero_lt_one).mpr rfl] at h
    linarith

theorem order_rigidity {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) :
    Tendsto (fun n => loss (d n)) atTop (𝓝 0) ↔ Tendsto d atTop (𝓝 1) := by
  constructor
  · intro h
    have h1 : Tendsto (fun n => (√(d n)-1)^2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) (fun n => stability (hd n)) h
    have h2 : Tendsto (fun n => √(d n)-1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h1.sqrt
    have h3 : Tendsto (fun n => √(d n)) atTop (𝓝 1) := by
      simpa using h2.add_const 1
    simpa only [Real.sq_sqrt (hd _).le, one_pow] using h3.pow 2
  · intro h
    simpa [loss] using (h.sub_const 1).sub (h.log one_ne_zero)

#print axioms stability
#print axioms loss_eq_zero
#print axioms dual_difference
#print axioms best_parameter
#print axioms only_parameter
#print axioms order_rigidity
end OrderProfile
