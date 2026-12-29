import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace SharpComparison
open Finset

/-- The compensating coefficient for the first of three groups. -/
def ratio (x y z : ℝ) : ℝ := (y-z)/(x-z)

theorem split_weight (x y z : ℝ) (h1 : z < y) (h2 : y < x) :
    0 < ratio x y z ∧ ratio x y z < 1 ∧
    ratio x y z * x - y + (1-ratio x y z)*z = 0 := by
  have h : 0 < x-z := by linarith
  unfold ratio
  refine ⟨div_pos (by linarith) h, (div_lt_one h).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem pulse_cut (a m : ℝ) :
    m/2 ≤ a*m ∨ m/2 ≤ -(a*m-m) := by
  by_cases h : m/2 ≤ a*m
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem affine_cancellation {ι : Type} (s : Finset ι) (d x : ι → ℝ)
    (h0 : ∑ i ∈ s, d i = 0) (h1 : ∑ i ∈ s, d i * x i = 0)
    (a b : ℝ) : (∑ i ∈ s, d i * (a + b * x i)) = 0 := by
  calc
    _ = ∑ i ∈ s, (a*d i + b*(d i*x i)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h0, h1]; ring

theorem pulse_bound {ι : Type} (s : Finset ι) (d x g : ι → ℝ)
    (h0 : ∑ i ∈ s, d i = 0) (h1 : ∑ i ∈ s, d i * x i = 0)
    (a b E : ℝ) (hd : ∀ i ∈ s, |d i| ≤ 1)
    (he : ∀ i ∈ s, |g i - (a + b * x i)| ≤ E) :
    |∑ i ∈ s, d i * g i| ≤ (s.card : ℝ) * E := by
  have hcancel := affine_cancellation s d x h0 h1 a b
  have hid : (∑ i ∈ s, d i * g i) =
      ∑ i ∈ s, d i * (g i - (a + b * x i)) := by
    simp only [mul_sub, sum_sub_distrib, hcancel, sub_zero]
  rw [hid]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, E := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hd i hi)).trans (he i hi)
    _ = (s.card : ℝ) * E := by rw [sum_const, nsmul_eq_mul]

theorem balance (h u c : ℝ) (hh : 0 < h) (hu : u = c * h^3) :
    c*h + u / h^2 = 2*c*h := by
  rw [hu]
  field_simp
  ring

#print axioms split_weight
#print axioms pulse_cut
#print axioms affine_cancellation
#print axioms pulse_bound
#print axioms balance
end SharpComparison
