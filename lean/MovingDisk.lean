import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace MovingDisk
open Finset

/-- Squared modulus of the image of λ(1+iξ) under w ↦ 2w-1. -/
def nodeSq (l x : ℝ) : ℝ := (2*l-1)^2 + (2*l*x)^2

theorem node_margin (l x : ℝ) (hl : 0 ≤ l) (hx : 2*l*(1+x^2) ≤ 1) :
    2*l ≤ 1-nodeSq l x := by
  unfold nodeSq
  nlinarith [mul_le_mul_of_nonneg_left hx hl]

/-- Difference between the squared moduli of 1-conj(a)z and z-a. -/
theorem disk_identity (a b u v : ℝ) :
    (1-a*u-b*v)^2+(a*v-b*u)^2-((u-a)^2+(v-b)^2) =
       (1-(a^2+b^2))*(1-(u^2+v^2)) := by ring

/-- Uniform loss for a moving zero at a real interior evaluation point. -/
theorem real_factor_loss (l x r : ℝ) (hl : 0 < l)
    (hx : 2*l*(1+x^2) ≤ 1) (hr : r^2 < 1) :
    ((r-(2*l-1))^2 + (2*l*x)^2) /
      ((1-(2*l-1)*r)^2 + (2*l*x*r)^2) ≤ 1 - l*(1-r^2)/2 := by
  have hn := node_margin l x hl.le hx
  unfold nodeSq at hn
  let den := (1-(2*l-1)*r)^2 + (2*l*x*r)^2
  let num := (r-(2*l-1))^2 + (2*l*x)^2
  have diff : den - num = (1-((2*l-1)^2+(2*l*x)^2))*(1-r^2) := by
    dsimp [den, num]
    ring
  have hd : 2*l*(1-r^2) ≤ den-num := by
    rw [diff]
    exact mul_le_mul_of_nonneg_right hn (by linarith)
  have hn0 : 0 ≤ num := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp : 0 < l*(1-r^2) := mul_pos hl (by linarith)
  have hd0 : 0 < den := by linarith
  have hdu : den ≤ 4 := by
    dsimp [den]
    have a1 : (2*l-1)^2+(2*l*x)^2 ≤ 1 := by linarith
    have a2 := mul_le_mul_of_nonneg_right a1 (sq_nonneg r)
    nlinarith [sq_nonneg (2*l-1+r),sq_nonneg (2*l*x)]
  change num / den ≤ _
  rw [div_le_iff₀ hd0]
  nlinarith [mul_le_mul_of_nonneg_left hdu hp.le]

theorem finite_decay {ι : Type} (s : Finset ι) (f l : ι → ℝ) (c : ℝ)
    (hp : ∀ j ∈ s, 0 ≤ f j) (hf : ∀ j ∈ s, f j ≤ 1-c*l j) :
    ∏ j ∈ s, f j ≤ Real.exp (-c * ∑ j ∈ s, l j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ hp
  intro i hi
  exact (hf i hi).trans (by linarith [Real.add_one_le_exp (-c*l i)])

theorem moving_zero_decay {ι : Type} (s : Finset ι) (l : ι → ℝ) (x r : ℝ)
    (hl : ∀ i ∈ s, 0 < l i) (hx : ∀ i ∈ s, 2*l i*(1+x^2) ≤ 1) (hr : r^2 < 1) :
    (∏ i ∈ s, (((r-(2*l i-1))^2 + (2*l i*x)^2) /
      ((1-(2*l i-1)*r)^2 + (2*l i*x*r)^2))) ≤
        Real.exp (-((1-r^2)/2) * ∑ i ∈ s, l i) := by
  refine finite_decay s _ l _ ?_ ?_
  · intro j _
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro j hj
    exact (real_factor_loss _ x r (hl j hj) (hx j hj) hr).trans (by linarith)

#print axioms moving_zero_decay
#print axioms node_margin
#print axioms disk_identity
#print axioms real_factor_loss
#print axioms finite_decay
open Filter Real
open scoped Topology

/-- Uniform in the frequency: x may vary with the length of the finite product. -/
theorem moving_zero_limit (l ξ : ℕ → ℝ) (r : ℝ)
    (hl : ∀ i, 0 < l i) (hx : ∀ n, ∀ i ∈ range n, 2*l i*(1+ξ n^2) ≤ 1) (hr : r^2 < 1)
    (diverges : Tendsto (fun n => ∑ i ∈ range n, l i) atTop atTop) :
    Tendsto (fun n => ∏ i ∈ range n, (((r-(2*l i-1))^2 + (2*l i*ξ n)^2) /
      ((1-(2*l i-1)*r)^2 + (2*l i*ξ n*r)^2))) atTop (𝓝 0) := by
  have hc : 0 < (1-r^2)/2 := by linarith
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (diverges.const_mul_atTop hc)
  refine squeeze_zero (fun n => ?_) (fun n => moving_zero_decay (range n) l (ξ n) r
    (fun i _ => hl i) (hx n) hr) ?_
  · apply Finset.prod_nonneg
    intro i _
    positivity
  · simpa only [Function.comp_def, neg_mul] using ht

/-- Endpoint conclusion once the paired contour has a uniform polynomial-times-exponential bound. -/
theorem contour_vanishes (R : ℂ) (S : ℕ → ℝ) (C b : ℝ) (hb : 0 < b)
    (hs : Tendsto S atTop atTop)
    (estimate : ∀ n, ‖R‖ ≤ C * ((1+S n)^4 * Real.exp (-b*S n))) :
    R = 0 := by
  have ht : Tendsto (fun n => 1 + S n) atTop atTop := tendsto_atTop_add_const_left _ _ hs
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) b hb).comp ht
  have hz : Tendsto (fun n => C * ((1+S n)^4 * Real.exp (-b*S n))) atTop (𝓝 0) := by
    have hm := hl.const_mul (C * Real.exp b)
    rw [mul_zero] at hm
    refine hm.congr (fun n => ?_)
    simp only [Function.comp_def]
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      show -b * (1+S n) = -b + -b*S n by ring, Real.exp_add, Real.exp_neg b]
    have hn := Real.exp_pos b
    field_simp
  exact norm_le_zero_iff.mp (ge_of_tendsto hz (Eventually.of_forall estimate))

#print axioms moving_zero_limit
#print axioms contour_vanishes
end MovingDisk
