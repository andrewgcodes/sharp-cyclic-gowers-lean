import SharpBalanceDefs
import SharpCoordExp

/-!
# Rational weighted substitutions

A polynomial is built by adjoining one letter on the left of an already
bounded expression. Inclusion-exclusion in the two blocks of variables
then extracts its mixed part as a coordinate Cross.
-/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord
set_option autoImplicit false
variable {d e m n : ℕ} {w : Fin d → ℕ} {G : Model e}

inductive Word (w : Fin d → ℕ) : ℕ → (Vec d → Vec d → ℝ) → Prop
  | const {k} (q : ℚ) : Word w k (fun _ _ => q)
  | left {k f} (i : Fin d) (h : Word w k f) :
      Word w (w i+k) (fun x y => x i * f x y)
  | right {k f} (i : Fin d) (h : Word w k f) :
      Word w (w i+k) (fun x y => y i * f x y)
  | add {k f g} (h : Word w k f) (h' : Word w k g) :
      Word w k (fun x y => f x y + g x y)
  | mono {k l f} (h : k ≤ l) (hf : Word w k f) : Word w l f

namespace Word
variable {f g : Vec d → Vec d → ℝ}

lemma zero : Word w n (fun _ _ => 0) := by simpa using const (w := w) (k := n) 0

lemma one : Word w n (fun _ _ => 1) := by simpa using const (w := w) (k := n) 1

lemma fst (i : Fin d) : Word w (w i) (fun x _ => x i) := by
  simpa using left i (one (w := w) (n := 0))

lemma snd (i : Fin d) : Word w (w i) (fun _ y => y i) := by
  simpa using right i (one (w := w) (n := 0))

lemma scale (q : ℚ) (h : Word w n f) : Word w n (fun x y => q * f x y) := by
  induction h with
  | const r => simpa using const (q*r)
  | left i _ ih => simpa only [mul_left_comm (q:ℝ)] using left i ih
  | right i _ ih => simpa only [mul_left_comm (q:ℝ)] using right i ih
  | add _ _ ih ig => simpa only [mul_add] using ih.add ig
  | mono h _ ih => exact ih.mono h

lemma sub (h : Word w n f) (h' : Word w n g) :
    Word w n (fun x y => f x y - g x y) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

lemma mul (h : Word w m f) (h' : Word w n g) :
    Word w (m+n) (fun x y => f x y * g x y) := by
  induction h with
  | const q => exact (h'.scale q).mono (Nat.le_add_left _ _)
  | left i _ ih => simpa only [Nat.add_assoc,mul_assoc] using left i ih
  | right i _ ih => simpa only [Nat.add_assoc,mul_assoc] using right i ih
  | add _ _ ih ig => simpa only [add_mul] using ih.add ig
  | mono h _ ih => exact ih.mono (Nat.add_le_add_right h _)

lemma sum {ι : Type} {F : ι → Vec d → Vec d → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Word w n (F i)) : Word w n (fun x y => ∑ i ∈ s, F i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mixedLeft (h : Word w n f) (i : Fin d) :
    Cross w (w i+n) (fun x y => x i * (f 0 y - f 0 0)) := by
  induction h with
  | const | left => simp only [Pi.zero_apply,zero_mul,sub_self,mul_zero];exact .zero
  | @right k f j h _ =>
    have word {k f} (hf : Word w k f) :
        Cross w (k + (w i + w j)) (fun x y => f 0 y * (x i * y j)) := by
      induction hf with
      | const q => exact .mono (Nat.le_add_left _ _) (.scale q (.pair i j))
      | left => simp only [Pi.zero_apply,zero_mul];exact .zero
      | right a _ ih => simpa only [Nat.add_assoc,mul_assoc] using Cross.right a ih
      | add _ _ ih ig => simpa only [add_mul] using ih.add ig
      | mono e _ ih => exact .mono (Nat.add_le_add_right e _) ih
    simp only [Pi.zero_apply,zero_mul,sub_zero]
    convert word h using 1
    · omega
    · funext x y;ring
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext x y;ring
  | mono e _ ih => exact .mono (Nat.add_le_add_left e _) ih

lemma mixedRight (h : Word w n f) (i : Fin d) :
    Cross w (w i+n) (fun x y => y i * (f x 0 - f 0 0)) := by
  induction h with
  | const | right => simp only [Pi.zero_apply,zero_mul,sub_self,mul_zero];exact .zero
  | @left k f j h _ =>
    have word {k f} (hf : Word w k f) :
        Cross w (k + (w j + w i)) (fun x y => f x 0 * (x j * y i)) := by
      induction hf with
      | const q => exact .mono (Nat.le_add_left _ _) (.scale q (.pair j i))
      | right => simp only [Pi.zero_apply,zero_mul];exact .zero
      | left a _ ih => simpa only [Nat.add_assoc,mul_assoc] using Cross.left a ih
      | add _ _ ih ig => simpa only [add_mul] using ih.add ig
      | mono e _ ih => exact .mono (Nat.add_le_add_right e _) ih
    simp only [Pi.zero_apply,zero_mul,sub_zero]
    convert word h using 1
    · omega
    · funext x y;ring
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext x y;ring
  | mono e _ ih => exact .mono (Nat.add_le_add_left e _) ih

theorem mixed (h : Word w n f) :
    Cross w n (fun x y => f x y - (f x 0 + f 0 y) + f 0 0) := by
  induction h with
  | const => simp only [sub_add_eq_sub_sub,sub_self,zero_sub,neg_add_cancel];exact .zero
  | left i hf ih =>
    convert (Cross.left i ih).add (hf.mixedLeft i) using 1
    funext x y;simp only [Pi.zero_apply];ring
  | right i hf ih =>
    convert (Cross.right i ih).add (hf.mixedRight i) using 1
    funext x y;simp only [Pi.zero_apply];ring
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext x y;ring
  | mono e _ ih => exact .mono e ih

lemma apply_cross {a} (h : Cross G.w n a) {x y : Vec d → Vec d → Vec e}
    (hx : ∀ i, Word w (G.w i) (fun u v => x u v i))
    (hy : ∀ i, Word w (G.w i) (fun u v => y u v i)) :
    Word w n (fun u v => a (x u v) (y u v)) := by
  induction h with
  | zero => exact zero
  | pair i j => exact (hx i).mul (hy j)
  | left i _ ih => exact (hx i).mul ih
  | right i _ ih => exact (hy i).mul ih
  | add _ _ ih ig => exact ih.add ig
  | scale q _ ih => exact ih.scale q
  | mono e _ ih => exact ih.mono e

lemma grading {X : Type} (D : Grading X) (h : Word w n f)
    {x y : X → Vec d} (hx : ∀ i, D.deg (w i) (fun u => x u i))
    (hy : ∀ i, D.deg (w i) (fun u => y u i)) : D.deg n (fun u => f (x u) (y u)) := by
  induction h with
  | const q => exact D.const _
  | left i _ ih => exact D.mul (hx i) ih
  | right i _ ih => exact D.mul (hy i) ih
  | add _ _ ih ig => exact D.add ih ig
  | mono e _ ih => exact D.mono e ih

end Word
#print axioms Word.mixed
end Cyclic.Sharp.Balance
