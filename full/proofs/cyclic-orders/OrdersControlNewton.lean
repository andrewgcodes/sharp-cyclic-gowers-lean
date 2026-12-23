import OrdersControlBinomial
import Mathlib.Algebra.Polynomial.Roots

/-! Newton coefficients by successive forward differences. The
coefficients are recovered from values on the nonnegative integers. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Finset Polynomial
set_option autoImplicit false
variable {k n : ℕ} {f g : ℝ → ℝ}

def delta (f : ℝ → ℝ) (x : ℝ) := f (x+1) - f x

def coeff (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j+1 => coeff (delta f) j

lemma degree_shift (h : uni.deg k f) (s : ℝ) : uni.deg k (fun t => f (t+s)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨taylor s p,by rwa [natDegree_taylor],fun t => (he _).trans (taylor_eval _ _ _).symm⟩

lemma degree_diff (h : uni.deg (k+1) f) (s : ℝ) :
    uni.deg k (fun t => f (t+s) - f t) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨taylor s p - p,?_,fun t => by simp only [he,eval_sub,taylor_eval]⟩
  by_cases hz : taylor s p - p = 0
  · simp [hz]
  have hp' : taylor s p ≠ 0 := fun h => hz (by simp [(taylor_eq_zero s p).mp h])
  have ht := degree_sub_lt_left (degree_taylor p s) hp' (leadingCoeff_taylor s p)
  rw [degree_eq_natDegree hz,degree_eq_natDegree hp',natDegree_taylor] at ht
  have hu : (taylor s p - p).natDegree < p.natDegree := by exact_mod_cast ht
  omega

lemma uni_constant (h : uni.deg 0 f) (x y : ℝ) : f x = f y := by
  obtain ⟨p,hp,he⟩ := h
  rw [he,he,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),eval_C,eval_C]

lemma uni_ext {a b : ℕ} (hf : uni.deg a f) (hg : uni.deg b g)
    (he : ∀ n : ℕ, f n = g n) : f = g := by
  obtain ⟨p,_,hp⟩ := hf
  obtain ⟨q,_,hq⟩ := hg
  have e : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (hp n).symm.trans ((he n).trans (hq n))
  funext t
  rw [hp,hq,e]

lemma delta_bin (n : ℕ) : delta (bin (n+1)) = bin n := by
  funext t;rw [delta,bin_step,add_sub_cancel_left]

lemma coeff_zero (k : ℕ) : coeff (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [coeff,show delta (fun _ => 0) = (fun _ => 0) from funext fun _ => sub_self _];exact ih

lemma coeff_bin (j k : ℕ) : coeff (bin j) k = if j = k then 1 else 0 := by
  induction k generalizing j with
  | zero => cases j <;> simp [coeff]
  | succ k ih =>
    cases j with
    | zero =>
      have h : delta (bin 0) = (fun _ => 0) := funext fun _ => sub_self _
      rw [coeff,h,coeff_zero,if_neg (by omega)]
    | succ j => rw [coeff,delta_bin,ih];simp

lemma coeff_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) : coeff (fun t => c * f t) k = c * coeff f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have he : delta (fun t => c*f t) = fun t => c * delta f t := funext fun _ => (mul_sub ..).symm
    rw [coeff,he,ih,coeff]

lemma coeff_sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (k : ℕ) :
    coeff (fun t => ∑ i, f i t) k = ∑ i, coeff (f i) k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have he : delta (fun t => ∑ i, f i t) = fun t => ∑ i, delta (f i) t :=
      by funext t; simp only [delta,sum_sub_distrib]
    simp only [coeff,he,ih (fun i => delta (f i))]

lemma coeff_int (h : ∀ n : ℕ, ∃ m : ℤ, f n = m) (k : ℕ) : ∃ m : ℤ, coeff f k = m := by
  induction k generalizing f with
  | zero => simpa only [coeff,Nat.cast_zero] using h 0
  | succ k ih =>
    apply ih (f := delta f)
    intro n
    obtain ⟨a,ha⟩ := h (n+1)
    obtain ⟨b,hb⟩ := h n
    exact ⟨a-b,by rw [delta,← Nat.cast_succ,ha,hb,Int.cast_sub]⟩

def curve {n : ℕ} (a : Fin n → ℝ) (t : ℝ) := ∑ j, a j * bin j t

lemma curve_coeff (a : Fin n → ℝ) (i : Fin n) : coeff (curve a) i = a i := by
  unfold curve
  rw [coeff_sum (fun j t => a j * bin j t)]
  simp [coeff_mul,coeff_bin,← Fin.ext_iff]

lemma degree_curve (a : Fin n → ℝ) : uni.deg (n-1) (curve a) := by
  apply uni.sum (f := fun j t => a j * bin j t)
  intro j _
  exact uni.scale _ (uni.mono (by omega : j.val ≤ n-1) (bin_deg uni uni_id j))

lemma delta_curve (a : Fin (n+1) → ℝ) (t : ℝ) :
    delta (curve a) t = curve (Fin.tail a) t := by
  rw [delta,curve,curve,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,bin_zero,Fin.val_succ,bin_step,mul_add,sum_add_distrib,
    add_sub_add_left_eq_sub,add_sub_cancel_left]
  rfl

theorem newton (hf : uni.deg k f) : curve (fun j : Fin (k+1) => coeff f j) = f := by
  induction k generalizing f with
  | zero =>
    funext t
    simp [curve,coeff,uni_constant hf t 0]
  | succ k ih =>
    let a := fun j : Fin (k+1+1) => coeff f j
    have he : curve (Fin.tail a) = delta f := ih (f := delta f) (degree_diff hf 1)
    apply uni_ext (degree_curve a) hf
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,curve,Fin.sum_univ_succ]
      simp [a,coeff]
    | succ n hn =>
      have ht := (delta_curve a n).trans (congrFun he n)
      rw [delta,delta,hn] at ht
      rw [Nat.cast_succ]
      exact sub_left_inj.mp ht

#print axioms degree_diff
#print axioms curve_coeff
#print axioms newton
end Cyclic.Orders.Nil.Period
