import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
namespace PrimeTransfer

def prefixSum (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a i

theorem abel (a q : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, a i * q i) =
    prefixSum a n * q n +
      ∑ i ∈ range n, prefixSum a (i + 1) * (q i - q (i + 1)) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have he : prefixSum a (n+1) = prefixSum a n + a n := by
      simp only [prefixSum, sum_range_succ]
    rw [he]
    ring

theorem telescope (q : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (q i - q (i + 1)) = q 0 - q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem abel_bound (a q : ℕ → ℝ) (n : ℕ) (E : ℝ)
    (pos : ∀ i, 0 ≤ q i) (dec : ∀ i, q (i+1) ≤ q i)
    (h : ∀ j ≤ n, |prefixSum a j| ≤ E) :
    |∑ i ∈ range n, a i * q i| ≤ E * q 0 := by
  rw [abel]
  refine (abs_add_le _ _).trans ?_
  have h₁ : |prefixSum a n * q n| ≤ E * q n := by
    rw [abs_mul, abs_of_nonneg (pos n)]
    exact mul_le_mul_of_nonneg_right (h n (le_refl _)) (pos n)
  have h₂ : |∑ i ∈ range n, prefixSum a (i+1) * (q i - q (i+1))| ≤
      E * (q 0 - q n) := by
    rw [← telescope, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro i hi
    have d := sub_nonneg.mpr (dec i)
    rw [abs_mul, abs_of_nonneg d]
    exact mul_le_mul_of_nonneg_right (h _ (mem_range.mp hi)) d
  linarith

/-- Index i stands for the integer i+2. Set b i to zero at composites. -/
theorem remove_log (b : ℕ → ℝ) (κ E : ℝ) (n : ℕ)
    (h : ∀ j ≤ n, |(∑ i ∈ range j, b i * Real.log (i + 2 : ℝ)) - j * κ| ≤ E) :
    |(∑ i ∈ range n, b i) - κ * (∑ i ∈ range n, 1 / Real.log (i + 2 : ℝ))| ≤
       E / Real.log 2 := by
  let a := fun i : ℕ => b i * Real.log (i + 2 : ℝ) - κ
  let q := fun i : ℕ => 1 / Real.log (i + 2 : ℝ)
  have hp (i : ℕ) : 0 < Real.log (i + 2 : ℝ) := by
    apply Real.log_pos
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have dec (i : ℕ) : q (i+1) ≤ q i := by
    apply one_div_le_one_div_of_le (hp i)
    apply Real.log_le_log
    · linarith [Nat.cast_nonneg (α := ℝ) i]
    · rw [Nat.cast_add, Nat.cast_one]
      linarith
  have H := abel_bound a q n E (fun i => (one_div_pos.mpr (hp i)).le) dec
    (by
      intro j hj
      simpa only [prefixSum, a, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using h j hj)
  have hq : q 0 = 1 / Real.log 2 := by simp [q]
  rw [hq, mul_one_div] at H
  refine le_trans (le_of_eq ?_) H
  congr 1
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [a, q]
  have hi := (hp i).ne'
  field_simp

#print axioms abel
#print axioms telescope
#print axioms abel_bound
#print axioms remove_log
end PrimeTransfer
