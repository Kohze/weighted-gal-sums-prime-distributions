import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Real MeasureTheory Set Filter
namespace GalRecovery

def gap (t : ℝ) : ℝ := (log (1+t) - log (1-t))/2 - t
def aux (t : ℝ) : ℝ := t^3/(1-t^2) - 3 * gap t
def density (t : ℝ) : ℝ := t^3 / gap t

lemma denom {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : 0 < 1-t^2 := by
  obtain ⟨hl,hu⟩ := ht
  nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+t by linarith)]

lemma gap_deriv {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt gap (t^2/(1-t^2)) t := by
  have hd := denom ht
  obtain ⟨hl,hu⟩ := ht
  have hp : 0 < 1+t := by linarith
  have hm : 0 < 1-t := by linarith
  have i := hasDerivAt_id' t
  have j := hasDerivAt_const t (1:ℝ)
  have a := (j.add i).log hp.ne'
  have b := (j.sub i).log hm.ne'
  convert (((a.sub b).div_const 2).sub i) using 1
  · rfl
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

lemma aux_deriv {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt aux (2*t^4/(1-t^2)^2) t := by
  have hd := denom ht
  have i := hasDerivAt_id' t
  have j := hasDerivAt_const t (1:ℝ)
  have h := (i.pow 3).div (j.sub (i.pow 2)) hd.ne'
  convert h.sub ((gap_deriv ht).const_mul 3) using 1
  · rfl
  simp only [Pi.sub_apply, Pi.pow_apply]
  field_simp
  ring

lemma gap_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < gap t := by
  have hs : StrictMonoOn gap (Ico (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun x hx =>
      (gap_deriv hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Ico]
    intro x hx
    have hc : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rw [(gap_deriv hc).deriv]
    exact div_pos (pow_pos hx.1 _) (denom hc)
  have h := hs (show (0:ℝ) ∈ Ico 0 1 by simp) ⟨ht.1.le,ht.2⟩ ht.1
  simpa [gap] using h

lemma aux_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < aux t := by
  have hs : StrictMonoOn aux (Ico (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun x hx =>
      (aux_deriv hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Ico]
    intro x hx
    have hc : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
    rw [(aux_deriv hc).deriv]
    exact div_pos (mul_pos (by norm_num) (pow_pos hx.1 _)) (pow_pos (denom hc) _)
  have h := hs (show (0:ℝ) ∈ Ico 0 1 by simp) ⟨ht.1.le,ht.2⟩ ht.1
  simpa [aux,gap] using h

theorem density_decreases : StrictAntiOn density (Ioo (0:ℝ) 1) := by
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    ((hasDerivAt_id' t).pow 3).div (gap_deriv ⟨ht.1.le,ht.2⟩) (gap_pos ht).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro t ht
  unfold density
  rw [show (fun t : ℝ => t^3 / gap t) = (fun t : ℝ => t)^3 / gap from rfl,
    (hd t ht).deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos (gap_pos ht) _)
  have h := mul_pos (pow_pos ht.1 2) (aux_pos ht)
  unfold aux at h
  have hden := denom (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
  norm_num [Pi.pow_apply]
  field_simp at h ⊢
  nlinarith

theorem numerator_ne_zero (μ : Measure ℝ) [IsFiniteMeasure μ] [NeZero μ]
    (mass : (∫ _ : ℝ, (1:ℝ) ∂μ) = 3) (pos : ∀ᵐ w ∂μ, 0 < w)
    (z : ℂ) (hz : z.re < 2) :
    (3 : ℂ) - (∫ w : ℝ, Complex.exp ((z-2)*w) ∂μ) ≠ 0 := by
  let f : ℝ → ℂ := fun w => Complex.exp ((z-2)*w)
  have hl : ∀ᵐ w ∂μ, ‖f w‖ < (1:ℝ) := by
    filter_upwards [pos] with w hw
    rw [show f w = Complex.exp ((z-2)*w) from rfl, Complex.norm_exp, Real.exp_lt_one_iff]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.sub_re, Complex.re_ofNat]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hz) hw
  have hc : Continuous f := by unfold f; fun_prop
  have hm : (fun w => ‖f w‖) ≤ᵐ[μ] (fun _ => (1:ℝ)) := hl.mono (fun _ a => a.le)
  have hi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable hm
  have hlt : (∫ w, ‖f w‖ ∂μ) < ∫ _ : ℝ, (1:ℝ) ∂μ := by
    refine lt_of_le_of_ne (integral_mono_ae hi.norm (integrable_const _) hm) ?_
    intro h
    have eq := (integral_eq_iff_of_ae_le hi.norm (integrable_const _) hm).mp h
    obtain ⟨w, hw, he⟩ := (hl.and eq).exists
    exact hw.ne he
  rw [mass] at hlt
  have hb := lt_of_le_of_lt (norm_integral_le_integral_norm f) hlt
  apply sub_ne_zero.mpr
  intro h
  change (3:ℂ) = ∫ w, f w ∂μ at h
  rw [← h] at hb
  norm_num at hb

#print axioms density_decreases
#print axioms numerator_ne_zero

open Finset
variable {ι E : Type} [AddCommGroup E]

theorem recover [DecidableEq ι] (A : ι → E →+ E)
    (B : E → Prop) (bsub : ∀ x y, B x → B y → B (x-y))
    (bst : ∀ i x, B x → B (A i x))
    (comm : ∀ i j x, A i (A j x) = A j (A i x))
    (P : E → Prop) (sub : ∀ x y, P x → P y → P (x-y))
    (stable : ∀ i x, P x → P (A i x))
    (sep : ∀ i j, i ≠ j → ∀ x, B x → P (A i x - A j x) → P x)
    (s : Finset ι) (v : ℕ → ι → E)
    (bv : ∀ n j, B (v n j))
    (step : ∀ n j, v (n+1) j = A j (v n j))
    (obs : ∀ n < s.card, P (∑ j ∈ s, v n j)) :
    ∀ j ∈ s, P (v 0 j) := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert i s hi ih =>
    let w : ℕ → ι → E := fun n j => v (n+1) j - A i (v n j)
    have ws (n : ℕ) (j : ι) : w (n+1) j = A j (w n j) := by
      unfold w
      rw [map_sub, step (n+1) j, step n j, comm i j]
    have wo (n : ℕ) (hn : n < s.card) : P (∑ j ∈ s, w n j) := by
      have h := sub _ _ (obs (n+1) (by rw [card_insert_of_notMem hi]; omega))
        (stable i _ (obs n (by rw [card_insert_of_notMem hi]; omega)))
      rw [sum_insert hi, sum_insert hi, map_add, step n i, add_sub_add_left_eq_sub] at h
      simpa only [w, sum_sub_distrib, map_sum] using h
    have old (j : ι) (hj : j ∈ s) : P (v 0 j) := by
      have hw := ih w (fun n a => bsub _ _ (bv (n+1) a) (bst i _ (bv n a))) ws wo j hj
      unfold w at hw
      rw [step] at hw
      exact sep j i (fun e => hi (e ▸ hj)) _ (bv 0 j) hw
    have total := obs 0 (by rw [card_insert_of_notMem hi]; omega)
    rw [sum_insert hi] at total
    have zero : P (0:E) := by simpa using sub _ _ total total
    have plus (x y : E) (hx : P x) (hy : P y) : P (x+y) := by
      simpa using sub x (0-y) hx (sub 0 y zero hy)
    have part : P (∑ j ∈ s, v 0 j) := by
      exact Finset.sum_induction (v 0) P plus zero old
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa using sub _ _ total part
    · exact old j hj

#print axioms recover

open scoped Topology

def bounded (f : ℝ → ℝ) : Prop := ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M
def converges (f : ℝ → ℝ) : Prop := ∃ L : ℝ, Tendsto f atTop (𝓝 L)

lemma bounded_sub (f g : ℝ → ℝ) (hf : bounded f) (hg : bounded g) :
    bounded (f-g) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  exact ⟨M+N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩

theorem contraction (f : ℝ → ℝ) (h c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (bf : bounded f)
    (hf : Tendsto (fun x => f x - c * f (x+h)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have iter (n : ℕ) : Tendsto (fun x => f x - c^n * f (x+(n:ℝ)*h)) atTop (𝓝 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := hf.comp (tendsto_atTop_add_const_right atTop ((n:ℝ)*h) tendsto_id)
      have s := ih.add (t.const_mul (c^n))
      simp only [Function.comp_def, id_eq, mul_zero, add_zero] at s
      convert s using 1
      funext x
      simp only [Nat.cast_succ, pow_succ, add_mul, one_mul, ← add_assoc]
      ring
  obtain ⟨M,hM⟩ := bf
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he2 : 0 < ε / 2 := half_pos he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const M
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he2)).exists
  filter_upwards [Metric.tendsto_nhds.mp (iter n) (ε/2) he2] with x hx
  rw [Real.dist_eq, sub_zero] at hx ⊢
  let z := c^n * f (x+(n:ℝ)*h)
  have hz : |z| < ε/2 := by
    dsimp [z]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hc n)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hc n)) hn
  calc |f x| = |(f x - z) + z| := by rw [sub_add_cancel]
       _ ≤ |f x - z| + |z| := abs_add_le _ _
       _ < ε/2 + ε/2 := add_lt_add hx hz
       _ = ε := add_halves ε

theorem shifted_limit (f : ℝ → ℝ) (h c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (bf : bounded f) (hf : converges (fun x => f x - c * f (x+h))) : converges f := by
  obtain ⟨L,hL⟩ := hf
  let a := L/(1-c)
  have ha : a - c*a = L := by
    dsimp [a]
    have hn : 0 < 1-c := by linarith
    field_simp
  have bg := bounded_sub f (fun _ => a) bf ⟨|a|,fun _ => le_rfl⟩
  have h := contraction _ h c hc hc' bg (by
    have hu := hL.sub_const L
    rw [sub_self] at hu
    convert hu using 1
    funext x
    simp only [Pi.sub_apply]
    linarith)
  refine ⟨a, ?_⟩
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using h.add_const a

#print axioms contraction
#print axioms shifted_limit

def translate (b a : ℝ) : (ℝ → ℝ) →+ (ℝ → ℝ) where
  toFun f x := b * f (x+a)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add]

lemma limits_sub (f g : ℝ → ℝ) (hf : converges f) (hg : converges g) :
    converges (f-g) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨x-y,hx.sub hy⟩

lemma high_low (a b u v : ℝ) (ha : 0 < a) (hb : b < a) (hb' : 0 ≤ b)
    (f : ℝ → ℝ) (bf : bounded f) (hf : converges (translate a u f - translate b v f)) :
    converges f := by
  apply shifted_limit f (v-u) (b/a) (div_nonneg hb' ha.le) ((div_lt_one ha).mpr hb) bf
  obtain ⟨L,hL⟩ := hf
  have h := (hL.comp (tendsto_atTop_add_const_right atTop (-u) tendsto_id)).div_const a
  refine ⟨L/a, ?_⟩
  convert h using 1
  funext x
  change f x - b / a * f (x + (v-u)) = (a*f (x + -u + u) - b*f (x + -u + v))/a
  rw [show x + -u + u = x by ring, show x + -u + v = x + (v-u) by ring]
  field_simp

theorem finite_alphabet [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (pos : ∀ i, 0 < b i) (inj : Function.Injective b)
    (v : ℕ → ι → ℝ → ℝ) (bv : ∀ n j, bounded (v n j))
    (step : ∀ n i, v (n+1) i = translate (b i) (a i) (v n i))
    (obs : ∀ n < s.card, converges (∑ i ∈ s, v n i)) :
    ∀ i ∈ s, converges (v 0 i) := by
  refine recover (fun i => translate (b i) (a i)) bounded bounded_sub ?_ ?_
    converges limits_sub ?_ ?_ s v bv step obs
  · intro i f hf
    obtain ⟨M,hM⟩ := hf
    refine ⟨b i * M, ?_⟩
    intro x
    change |b i * f (x+a i)| ≤ _
    rw [abs_mul, abs_of_pos (pos i)]
    exact mul_le_mul_of_nonneg_left (hM _) (pos i).le
  · intro i j f
    funext x
    change b i * (b j * f (x+a i+a j)) = b j * (b i * f (x+a j+a i))
    rw [show x+a i+a j = x+a j+a i by ring]
    ring
  · intro i f hf
    obtain ⟨L,hL⟩ := hf
    exact ⟨b i * L,(hL.comp (tendsto_atTop_add_const_right atTop (a i) tendsto_id)).const_mul (b i)⟩
  · intro i j hne f bf hf
    rcases lt_or_gt_of_ne (inj.ne hne) with h | h
    · have h0 := limits_sub _ _ hf hf
      rw [sub_self] at h0
      have hh := limits_sub _ _ h0 hf
      rw [zero_sub, neg_sub] at hh
      exact high_low _ _ _ _ (pos j) h (pos i).le f bf hh
    · exact high_low _ _ _ _ (pos i) h (pos j).le f bf hf

#print axioms finite_alphabet
end GalRecovery

namespace ResonanceMarks

abbrev Match := Fin 3 × Fin 3 × Bool × Bool

def site (b c : ℝ) (i : Fin 3) : ℝ := if i.val = 1 then c else b

def weight (b c v l r g : ℝ) (u : Match) : ℝ :=
  let (i,j,a,d) := u
  if i.val+a.toNat = j.val+d.toNat then
    site b c i * site b c j * v^(a.toNat+d.toNat) *
      l^(a.toNat-d.toNat) * r^(d.toNat-a.toNat) * g^(min a.toNat d.toNat)
  else 0

set_option maxHeartbeats 800000 in
theorem marked_sum (b c v l r g : ℝ) :
    (∑ u : Match, weight b c v l r g u) =
    (2*b^2+c^2)*(1+v^2*g)+2*v*b*c*(l+r) := by
  simp only [Match, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool]
  norm_num [weight,site]
  ring

theorem marked_product {P : Type} [Fintype P] [DecidableEq P]
    (b c v l r g : P → ℝ) (unit : ∀ p, 2*(b p)^2+(c p)^2=1) :
    (∑ u : P → Match, ∏ p, weight (b p) (c p) (v p) (l p) (r p) (g p) (u p))
      = ∏ p, (1+(v p)^2*g p+2*v p*b p*c p*(l p+r p)) := by
  rw [← Fintype.prod_sum (κ := fun _ : P => Match)
    (fun p u => weight (b p) (c p) (v p) (l p) (r p) (g p) u)]
  apply Finset.prod_congr rfl
  intro p _
  rw [marked_sum, unit, one_mul]

#print axioms marked_sum
#print axioms marked_product
end ResonanceMarks
