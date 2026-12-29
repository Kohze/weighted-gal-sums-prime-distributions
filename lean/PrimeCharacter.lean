import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Finset
namespace PrimeCharacter

def chi (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => t * chi t (n+1) - chi t n

lemma recu (t : ℝ) (n : ℕ) : chi t (n+2) = t*chi t (n+1)-chi t n := by rw [chi]

theorem addition (t : ℝ) (m n : ℕ) :
    chi t (m+n+2) = chi t (m+1) * chi t (n+1) - chi t m * chi t n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [chi]
    ring
  | one =>
    simp only [chi]
    ring
  | more n h0 h1 =>
    rw [show m + (n+2) + 2 = m + n + 2 + 2 by omega, recu t (m+n+2),
      show m+n+2+1 = m+(n+1)+2 by omega,h1,h0,
      show n + 2 + 1 = n + 1 + 2 by omega,recu t (n+1),recu t n]
    ring

theorem square_decomposition (t : ℝ) (n : ℕ) :
    (chi t n)^2 = ∑ j ∈ range (n+1), chi t (2*j) := by
  induction n with
  | zero => simp [chi]
  | succ n ih =>
    rw [sum_range_succ, ← ih,show 2*(n+1) = n+n+2 by omega, addition]
    ring

variable {ι : Type} [DecidableEq ι] {α : Type}

def moment (P : Finset α) (w : α → ℝ) (f : ι → α → ℝ) (i j : ι) : ℝ :=
  ∑ p ∈ P, w p * f i p * f j p

theorem expand (P : Finset α) (w : α → ℝ) (I : Finset ι)
    (f : ι → α → ℝ) (c : ι → ℝ) (X : ℝ) :
    (∑ p ∈ P, w p * (∑ i ∈ I, c i * f i p)^2) - (∑ i ∈ I, c i^2)*X =
    ∑ i ∈ I, ∑ j ∈ I, c i*c j*(moment P w f i j - if i=j then X else 0) := by
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · simp only [moment, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro p hp
    ring
  · rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    simp [mul_ite, hi, pow_two]


theorem moment_bound (P : Finset α) (w : α → ℝ) (I : Finset ι)
    (f : ι → α → ℝ) (c : ι → ℝ) (X E : ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, |moment P w f i j - (if i=j then X else 0)| ≤ E) :
    |(∑ p ∈ P, w p * (∑ i ∈ I, c i * f i p)^2) - (∑ i ∈ I, c i^2)*X| ≤
      (∑ i ∈ I, |c i|)^2 * E := by
  rw [expand]
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [pow_two, sum_mul, sum_mul]
  apply sum_le_sum
  intro i hi
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro j hj
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem symmetric_power (P : Finset α) (w t : α → ℝ) (n : ℕ) (X E : ℝ)
    (h : ∀ i ∈ range (n+1), ∀ j ∈ range (n+1),
      |moment P w (fun k p => chi (t p) (2*k)) i j - (if i=j then X else 0)| ≤ E) :
    |(∑ p ∈ P, w p * (chi (t p) n)^4) - ((n:ℝ)+1)*X| ≤ ((n:ℝ)+1)^2*E := by
  have H := moment_bound P w (range (n+1)) (fun k p => chi (t p) (2*k))
    (fun _ => 1) X E h
  simp only [one_mul, one_pow, abs_one, sum_const, card_range, nsmul_eq_mul, mul_one,
     Nat.cast_add, Nat.cast_one, ← square_decomposition] at H
  simpa only [← pow_mul] using H

#print axioms addition
#print axioms square_decomposition
#print axioms expand
#print axioms moment_bound
#print axioms symmetric_power
end PrimeCharacter

namespace FourierBin

def binMatches (A B : Finset ℕ) (r s : ℕ) :=
  (A ×ˢ B).filter (fun x => x.1*r=x.2*s)

lemma partial_square {J : Type} (P : Finset J) (A : Finset ℕ) (p : J → ℕ)
    (h : Set.InjOn p P) (ha : ∀ x ∈ P, p x ∈ A) (f : ℕ → ℝ) :
    (∑ x ∈ P, f (p x)^2) ≤ ∑ a ∈ A, f a^2 := by
  have sub : P.image p ⊆ A := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact ha x hx
  rw [← Finset.sum_image (f := fun a => f a ^ 2) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg _)

theorem matched_bin (A B : Finset ℕ) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (f : ℕ → ℝ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ax : ∑ a ∈ A, f a^2 = x^2) (byy : ∑ b ∈ B, f b^2 = y^2) :
    (∑ u ∈ binMatches A B r s, f u.1*f u.2) ≤ x*y := by
  let P := binMatches A B r s
  have info {z : ℕ × ℕ} (h : z ∈ P) : (z.1 ∈ A ∧ z.2 ∈ B) ∧ z.1*r = z.2*s :=
    ⟨mem_product.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have ha : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
    intro i hi j hj e
    apply Prod.ext e
    apply Nat.eq_of_mul_eq_mul_right hs
    rw [← (info hi).2, ← (info hj).2,e]
  have hb : Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) := by
    intro i hi j hj e
    refine Prod.ext ?_ e
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [(info hi).2, (info hj).2,e]
  have h1 := partial_square P A _ ha (fun _ h => (info h).1.1) f
  have h2 := partial_square P B _ hb (fun _ h => (info h).1.2) f
  rw [ax] at h1
  rw [byy] at h2
  have h3 := sum_mul_sq_le_sq_mul_sq P (fun z => f z.1) (fun z => f z.2)
  have h4 := h3.trans (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h4
  change (∑ u ∈ P, f u.1 * f u.2) ≤ x*y
  nlinarith [mul_nonneg hx hy]

theorem frequency (m n r s : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hs : 0 < s) (h : m*r=n*s) (T : ℝ) :
    |(⌊T*Real.log m⌋:ℝ) - (⌊T*Real.log n⌋:ℝ) + T*(Real.log r-Real.log s)| < 1 := by
  have hh : (m:ℝ)*r = (n:ℝ)*s := by exact_mod_cast h
  have he := congrArg Real.log hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at he
  have e := congrArg (fun x : ℝ => T*x) he
  apply abs_lt.mpr
  constructor <;> linarith [Int.floor_le (T*Real.log m), Int.lt_floor_add_one (T*Real.log m),
    Int.floor_le (T*Real.log n), Int.lt_floor_add_one (T*Real.log n)]

#print axioms matched_bin
#print axioms frequency
end FourierBin
