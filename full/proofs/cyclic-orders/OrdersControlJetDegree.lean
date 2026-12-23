import OrdersControlNewton
import SharpControlWords

/-!
# Weighted degree with one extra time variable

Taking one forward difference lowers total degree by one. Evaluating
the result at zero gives a rational weighted polynomial in the two
remaining blocks, with the coefficient index deducted from its budget.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Cyclic.Sharp.Balance (Word)
set_option autoImplicit false
variable {d e k l : ℕ} {w : Fin e → ℕ} {G : Model d}

abbrev Expr (e : ℕ) := Vec e → Vec e → ℝ → ℝ

inductive Deg (w : Fin e → ℕ) : ℕ → Expr e → Prop
  | term {k f} (h : Word w k f) : Deg w k (fun x y _ => f x y)
  | time : Deg w 1 (fun _ _ t => t)
  | add {k f g} (h : Deg w k f) (h' : Deg w k g) :
      Deg w k (fun x y t => f x y t + g x y t)
  | mul {k l f g} (h : Deg w k f) (h' : Deg w l g) :
      Deg w (k+l) (fun x y t => f x y t * g x y t)
  | mono {k l f} (h : k ≤ l) (hf : Deg w k f) : Deg w l f

namespace Deg
variable {f g : Expr e}

lemma zero : Deg w k (fun _ _ _ => 0) := .term Word.zero
lemma one : Deg w k (fun _ _ _ => 1) := .term Word.one
lemma const (q : ℚ) : Deg w k (fun _ _ _ => q) := .term (.const q)

lemma scale (q : ℚ) (hf : Deg w k f) : Deg w k (fun x y t => q * f x y t) := by
  simpa only [zero_add] using (const (w := w) (k := 0) q).mul hf

lemma sub (h : Deg w k f) (h' : Deg w k g) : Deg w k (fun x y t => f x y t - g x y t) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

lemma sum {ι : Type} {F : ι → Expr e} {s : Finset ι}
    (h : ∀ i ∈ s, Deg w k (F i)) : Deg w k (fun x y t => ∑ i ∈ s, F i x y t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma choose (h : Deg w 1 f) (n : ℕ) : Deg w n (fun x y t => bin n (f x y t)) := by
  induction n with
  | zero => exact one
  | succ n ih =>
    have hh := (ih.mul (h.sub (const n))).scale (((n:ℚ)+1)⁻¹)
    simpa only [bin_succ,div_eq_inv_mul,Rat.cast_inv,Rat.cast_add,Rat.cast_one,
      Rat.cast_natCast] using hh

lemma shift (h : Deg w k f) : Deg w k (fun x y t => f x y (t+1)) := by
  induction h with
  | term h => exact .term h
  | time => exact Deg.time.add one
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | mono ht _ ih => exact ih.mono ht

lemma constant (h : Deg w k f) (hk : k = 0) (x y : Vec e) (t u : ℝ) :
    f x y t = f x y u := by
  induction h with
  | term => rfl
  | time => omega
  | add _ _ ih ig | mul _ _ ih ig => simp only [ih (by omega),ig (by omega)]
  | mono _ _ ih => exact ih (by omega)

lemma difference (h : Deg w k f) : Deg w (k-1) (fun x y t => delta (f x y) t) := by
  induction h with
  | term => simp only [delta,sub_self];exact zero
  | time => simp only [delta,add_sub_cancel_left];exact one
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext x y t;unfold delta;ring
  | @mul k l f g h h' ih ig =>
    have h₁ : Deg w (k+l-1) (fun x y t => delta (f x y) t * g x y (t+1)) := by
      by_cases he : k = 0
      · have hz (x y : Vec e) (t : ℝ) : delta (f x y) t = 0 :=
          sub_eq_zero.mpr (h.constant he _ _ _ _)
        simp only [hz,zero_mul]
        exact zero
      exact (ih.mul h'.shift).mono (by omega)
    have h₂ : Deg w (k+l-1) (fun x y t => f x y t * delta (g x y) t) := by
      by_cases he : l = 0
      · have hz (x y : Vec e) (t : ℝ) : delta (g x y) t = 0 :=
          sub_eq_zero.mpr (h'.constant he _ _ _ _)
        simp only [hz,mul_zero]
        exact zero
      exact (h.mul ig).mono (by omega)
    convert h₁.add h₂ using 1
    funext x y t;unfold delta;ring
  | mono _ _ ih => exact ih.mono (by omega)

lemma at_zero (h : Deg w k f) : Word w k (fun x y => f x y 0) := by
  induction h with
  | term h => exact h
  | time => exact Word.zero
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | mono h _ ih => exact ih.mono h

lemma coefficient (h : Deg w k f) (j : ℕ) :
    Word w (k-j) (fun x y => coeff (f x y) j) := by
  induction j generalizing k f with
  | zero => exact h.at_zero
  | succ j ih =>
    rw [Nat.add_comm j 1,← Nat.sub_sub,Nat.add_comm 1 j]
    exact ih h.difference

variable {a b : Vec e → Vec e → ℝ → Vec d}

lemma cross {F} (h : Cross G.w k F)
    (ha : ∀ j, Deg w (G.w j) (fun x y t => a x y t j))
    (hb : ∀ j, Deg w (G.w j) (fun x y t => b x y t j)) :
    Deg w k (fun x y t => F (a x y t) (b x y t)) := by
  induction h with
  | zero => exact zero
  | pair i j => exact (ha i).mul (hb j)
  | left i _ ih => exact (ha i).mul ih
  | right i _ ih => exact (hb i).mul ih
  | scale q _ ih => exact ih.scale q
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

lemma prod (ha : ∀ j, Deg w (G.w j) (fun x y t => a x y t j))
    (hb : ∀ j, Deg w (G.w j) (fun x y t => b x y t j)) (i : Fin d) :
    Deg w (G.w i) (fun x y t => G.mul (a x y t) (b x y t) i) := by
  simpa only [sub_add_cancel] using
    (cross (G.law i) (a := a) (b := b) ha hb).add ((ha i).add (hb i))

end Deg
#print axioms Deg.coefficient
#print axioms Deg.prod
end Cyclic.Orders.Nil.Period
