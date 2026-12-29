import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace UniformSite
open Real Set

def gap (r : ℝ) :=
  (1+r^2)*(log (1+r^2)-log 2) - 2*r^2*log r + (1-r)^2

def slope (r : ℝ) :=
  2*r*(log (1+r^2) - log 2 - 2*log r) + 2*(r-1)

theorem slope_sign {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    slope r ≤ 0 := by
  have hc : 0 ≤ 1/r - 1 := sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by linarith))
  have hl := Real.quadratic_le_exp_of_nonneg hc
  have he : (1+r^2)/(2*r^2) = 1 + (1/r-1) + (1/r-1)^2/2 := by
    field_simp
    ring
  rw [← he] at hl
  have h := Real.log_le_log (by positivity) hl
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
  have m := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_sub r (1/r), mul_one_div_cancel hr.ne'] at m
  unfold slope
  linarith

theorem gap_derivative {r : ℝ} (hr : 0 < r) : HasDerivAt gap (slope r) r := by
  have hi := hasDerivAt_id' r
  have h1 := hasDerivAt_const r (1:ℝ)
  have h2 := hasDerivAt_const r (2:ℝ)
  have hl := hasDerivAt_const r (log 2)
  have hu := h1.add (hi.pow 2)
  have hd := ((hu.mul ((hu.log (by change 1+r^2 ≠ 0; positivity)).sub hl)).sub
    ((h2.mul (hi.pow 2)).mul (hi.log hr.ne'))).add ((h1.sub hi).pow 2)
  convert hd using 1
  · rfl
  · simp only [slope, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Nat.cast_ofNat]
    field_simp
    ring

theorem nonnegative_gap {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ gap r := by
  have hm : AntitoneOn gap (Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact fun x hx => (gap_derivative hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (gap_derivative (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have ht : x ∈ Ioc (0:ℝ) 1 := interior_subset hx
      rw [(gap_derivative ht.1).deriv]
      exact slope_sign ht.1 ht.2
  have h := hm ⟨hr,hr1⟩ ⟨zero_lt_one,le_rfl⟩ hr1
  have he : gap 1 = 0 := by norm_num [gap]
  exact he ▸ h

/-- Ratio of the smaller amplitude to the larger one is r. -/
theorem binary_uniform {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    log 2 + r^2/(1+r^2)*log (r^2/(1+r^2)) +
      1/(1+r^2)*log (1/(1+r^2)) ≤ 1 - 2*r/(1+r^2) := by
  have h := nonnegative_gap hr hr1
  unfold gap at h
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat,
    Real.log_div (by norm_num) (by positivity), Real.log_one]
  field_simp
  nlinarith

#print axioms slope_sign
#print axioms gap_derivative
#print axioms nonnegative_gap
#print axioms binary_uniform
end UniformSite

namespace Support
open Finset
variable {A B : Type} [Fintype A] [Fintype B]
def qnorm (q : ℝ) (f : A → ℝ) : ℝ := (∑ i, f i ^ q) ^ (1 / q : ℝ)
def form (K : A → A → ℝ) (f g : A → ℝ) : ℝ := ∑ i, ∑ j, K i j * f i * g j
def Bound (q : ℝ) (K : A → A → ℝ) (M : ℝ) : Prop :=
  ∀ (f g : A → ℝ), (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
    form K f g ≤ M * qnorm q f * qnorm q g

def tensor (K : A → A → ℝ) (L : B → B → ℝ) (u v : A × B) : ℝ :=
  K u.1 v.1 * L u.2 v.2

theorem qnorm_nonneg (q : ℝ) {f : A → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ qnorm q f :=
  Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) _

theorem slices {q : ℝ} (hq : 0 < q) (f : A × B → ℝ) (hf : ∀ i, 0 ≤ f i) :
    qnorm q (fun i => qnorm q (fun j => f (i,j))) = qnorm q f := by
  unfold qnorm
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← Real.rpow_mul (sum_nonneg fun j _ => Real.rpow_nonneg (hf (i,j)) _),
      one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]

theorem tensor_bound {q M N : ℝ} {K : A → A → ℝ} {L : B → B → ℝ}
    (hq : 0 < q) (hK : ∀ i j, 0 ≤ K i j) (hn : 0 ≤ N)
    (a : Bound q K M) (b : Bound q L N) :
    Bound q (tensor K L) (M*N) := by
  intro f g hf hg
  let F := fun i j => f (i,j)
  let G := fun i j => g (i,j)
  let u := fun i => qnorm q (F i)
  let v := fun i => qnorm q (G i)
  have rearrange : form (tensor K L) f g = ∑ i, ∑ j, K i j * form L (F i) (G j) := by
    simp only [form, Fintype.sum_prod_type, tensor, mul_sum, F, G]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  rw [rearrange]
  calc
    _ ≤ N * form K u v := by
      simp only [form, mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left
        (b (F i) (G j) (fun k => hf (i,k)) (fun k => hg (j,k))) (hK i j)
      unfold form at h
      simp only [mul_sum] at h
      refine h.trans (le_of_eq ?_)
      unfold u v
      ring
    _ ≤ N * (M * qnorm q u * qnorm q v) := mul_le_mul_of_nonneg_left
          (a u v (fun i => qnorm_nonneg q (fun k => hf (i,k)))
                 (fun j => qnorm_nonneg q (fun k => hg (j,k)))) hn
    _ = _ := by
      unfold u v F G
      rw [slices hq f hf, slices hq g hg]
      ring

theorem support_cost {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2)
    (S : Finset A) (f : A → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i, i ∉ S → f i = 0) :
    (qnorm q f)^2 ≤ (S.card : ℝ) ^ (2/q-1) * ∑ i, (f i)^2 := by
  have p : 1 ≤ 2/q := by rw [le_div_iff₀ hq]; linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (f := fun i => f i ^ q)
    p (fun i _ => Real.rpow_nonneg (hf i) _)
  have he (i : A) : (f i ^ q) ^ (2/q : ℝ) = (f i)^2 := by
    rw [← Real.rpow_mul (hf i), mul_div_cancel₀ _ hq.ne', Real.rpow_two]
  simp only [he] at h
  have he₁ : ∑ i ∈ S, f i ^ q = ∑ i, f i ^ q :=
    sum_subset (subset_univ _) fun i _ hi => by rw [hs i hi, Real.zero_rpow hq.ne']
  have he₂ : ∑ i ∈ S, (f i)^2 = ∑ i, (f i)^2 :=
    sum_subset (subset_univ _) fun i _ hi => by simp [hs i hi]
  rw [he₁,he₂] at h
  unfold qnorm
  rw [← Real.rpow_two, ← Real.rpow_mul (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _),
      show 1 / q * 2 = 2 / q by ring]
  exact h

theorem support_bound {q M : ℝ} {K : A → A → ℝ}
    (hq : 0 < q) (hq2 : q ≤ 2) (hm : 0 ≤ M) (h : Bound q K M)
    (S : Finset A) (f : A → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i, i ∉ S → f i = 0) (unit : ∑ i, (f i)^2 = 1) :
    form K f f ≤ M * (S.card : ℝ) ^ (2/q-1) := by
  refine (h f f hf hf).trans ?_
  rw [mul_assoc, ← sq]
  have u := support_cost hq hq2 S f hf hs
  rw [unit, mul_one] at u
  exact mul_le_mul_of_nonneg_left u hm

/-- A finite product in any bracketing, with potentially different alphabets. -/
inductive Certificate (q : ℝ) : (A : Type) → [Fintype A] → (A → A → ℝ) → ℝ → Prop
  | leaf {A : Type} [Fintype A] {K : A → A → ℝ} {M : ℝ}
      (hk : ∀ i j, 0 ≤ K i j) (hm : 0 ≤ M) (h : Bound q K M) : Certificate q A K M
  | join {A B : Type} [Fintype A] [Fintype B] {K : A → A → ℝ} {L : B → B → ℝ}
      {M N : ℝ} (a : Certificate q A K M) (b : Certificate q B L N) :
      Certificate q (A × B) (tensor K L) (M*N)

theorem product_bound {q M : ℝ} {K : A → A → ℝ} (hq : 0 < q)
    (c : Certificate q A K M) :
    (∀ i j, 0 ≤ K i j) ∧ 0 ≤ M ∧ Bound q K M := by
  induction c with
  | leaf hk hm h => exact ⟨hk,hm,h⟩
  | join _ _ a b =>
    exact ⟨fun i j => mul_nonneg (a.1 _ _) (b.1 _ _), mul_nonneg a.2.1 b.2.1,
      tensor_bound hq a.1 b.2.1 a.2.2 b.2.2⟩

/-- Both manuscript upper bounds use this exponent, including irregular supports. -/
theorem tensor_support {y M : ℝ} {K : A → A → ℝ} (hy : 0 ≤ y)
    (c : Certificate (2/(1+y)) A K M)
    (S : Finset A) (f : A → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i, i ∉ S → f i = 0) (unit : ∑ i, (f i)^2 = 1) :
    form K f f ≤ M * (S.card : ℝ) ^ y := by
  have hp : 0 < 1+y := by linarith
  have hq : 0 < 2/(1+y) := by positivity
  have hu : 2/(1+y) ≤ 2 := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨_,hm,h⟩ := product_bound hq c
  have a := support_bound hq hu hm h S f hf hs unit
  rw [show 2/(2/(1+y))-1=y by field_simp; ring] at a
  exact a

def entropy (p : A → ℝ) : ℝ := -(∑ i, p i * Real.log (p i))

/-- The diagonal entropy cost also holds for probability vectors with zeros. -/
theorem entropy_moment (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {r : ℝ} (hr : 0 < r) :
    Real.exp ((1-r)*entropy p) ≤ ∑ i, p i ^ r := by
  have he := convexOn_exp.map_sum_le (show ∀ i ∈ (univ : Finset A), 0 ≤ p i from fun i _ => hp i) hs
    (fun i _ => Set.mem_univ ((r-1) * Real.log (p i)))
  simp only [smul_eq_mul] at he
  have hleft : (1-r)*entropy p = ∑ i, p i * ((r-1)*Real.log (p i)) := by
    unfold entropy
    rw [mul_neg, ← neg_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hleft]
  refine he.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro i _
  rcases (hp i).eq_or_lt with h|h
  · rw [← h, zero_mul, Real.zero_rpow hr.ne']
  · rw [Real.rpow_def_of_pos h, ← Real.exp_log h, Real.log_exp,
        ← Real.exp_add]
    congr 1
    ring

theorem entropy_cost (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (y*entropy p) ≤ (∑ i, p i ^ (1 / (1+y) : ℝ)) ^ (1+y : ℝ) := by
  have h0 : 0 < 1+y := by linarith
  have h := Real.rpow_le_rpow (Real.exp_pos _).le
    (entropy_moment p hp hs (one_div_pos.mpr h0)) h0.le
  rw [← Real.exp_mul, show (1-1/(1+y))*entropy p*(1+y)=y*entropy p by
    field_simp
    ring] at h
  exact h

/-- Large local entries use the tangent at the uniform vector.
The entropy hypothesis is the binary variational inequality at v = 1. -/
theorem tangent_gain {a t y h : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hy : 0 ≤ y) (hty : 2*y ≤ t)
    (hh : Real.log 2 - h ≤ 1-a) :
    Real.log (1+t*a) - y*h ≤ Real.log (1+t) - y*Real.log 2 := by
  have hp : 0 < 1+t := by linarith
  have hp' : 0 < 1+t*a := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp' hp)
  rw [Real.log_div hp'.ne' hp.ne'] at hlog
  have q : y ≤ t/(1+t) := by
    rw [le_div_iff₀ hp]
    nlinarith
  have aux : (1+t*a)/(1+t)-1 = -(t/(1+t))*(1-a) := by
    field_simp
    ring
  rw [aux] at hlog
  linarith [mul_le_mul_of_nonneg_left hh hy,
    mul_le_mul_of_nonneg_right q (sub_nonneg.mpr ha1)]

theorem corrected_site (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a t y : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hy : 0 ≤ y) (hty : 2*y ≤ t)
    (hh : Real.log 2 - entropy p ≤ 1-a) :
    (1+t*a) / (∑ i, p i ^ (1 / (1+y) : ℝ)) ^ (1+y : ℝ)
      ≤ (1+t) / Real.exp (y*Real.log 2) := by
  have h := tangent_gain ha ha1 ht ht1 hy hty hh
  have ha' : 0 < 1+t*a := by positivity
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log ha', Real.exp_log (by linarith : 0 < 1+t)] at he
  exact le_trans (div_le_div_of_nonneg_left ha'.le (Real.exp_pos _) (entropy_cost p hp hs hy)) he

#print axioms tangent_gain
#print axioms corrected_site

#print axioms entropy_moment
#print axioms entropy_cost

#print axioms product_bound
#print axioms tensor_support

#print axioms slices
#print axioms tensor_bound
#print axioms support_cost
#print axioms support_bound
/-- The probability vector associated with an amplitude ratio in [0,1]. -/
def pair (r : ℝ) (i : Bool) := if i then r^2/(1+r^2) else 1/(1+r^2)

theorem binary_large_entry {t r y : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hy : 0 ≤ y) (hty : 2*y ≤ t) :
    (1+t*(2*r/(1+r^2))) / (∑ i, pair r i ^ (1 / (1+y) : ℝ)) ^ (1+y : ℝ)
      ≤ (1+t) / Real.exp (y*Real.log 2) := by
  refine corrected_site (pair r) ?_ ?_ (by positivity) ?_ ht ht1 hy hty ?_
  · intro i
    unfold pair
    split <;> positivity
  · rw [Fintype.sum_bool]
    simp only [pair, ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · rw [div_le_iff₀ (by positivity : 0 < 1+r^2)]
    nlinarith [sq_nonneg (1-r)]
  · unfold entropy
    rw [Fintype.sum_bool]
    simp only [pair, ite_true, Bool.false_eq_true, ite_false]
    rcases hr.eq_or_lt with h|h
    · rw [← h]
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num
      linarith
    · linarith [UniformSite.binary_uniform h hr1]

#print axioms binary_large_entry
end Support
