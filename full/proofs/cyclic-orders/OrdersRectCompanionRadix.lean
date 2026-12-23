import OrdersRectCompanionDefs

/-! Carry-free radix encoding. Both the original digits and the sums
of any two digits lie below the radix. The estimates precede reduction
in the cyclic group. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
set_option autoImplicit false

namespace Radix

variable {b n S p : ℕ}

def encode (b : ℕ) (x : Fin n → ℕ) := ∑ i, x i * b^i.val

lemma succ (b : ℕ) (x : Fin (n+1) → ℕ) :
    encode b x = x 0 + b * encode b (Fin.tail x) := by
  rw [encode,Fin.sum_univ_succ,encode,mul_sum,Fin.val_zero,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ]
  change x i.succ * (b ^ i.val * b) = b * (x i.succ * b ^ i.val)
  ring

lemma bound (x : Fin n → ℕ) (hx : ∀ i, x i < b) : encode b x < b^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [succ,pow_succ']
    have h : encode b (Fin.tail x) + 1 ≤ b^n := ih _ fun i => hx i.succ
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left b h)
    rw [mul_add,mul_one]
    exact (Nat.add_lt_add_right (hx 0) _).trans_eq (Nat.add_comm _ _)

lemma unique (x y : Fin n → ℕ) (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (he : encode b x = encode b y) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [succ,succ] at he
    have h₀ := congrArg (fun t => t % b) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx 0),Nat.mod_eq_of_lt (hy 0)] at h₀
    rw [h₀] at he
    have ht : Fin.tail x = Fin.tail y :=
      ih _ _ (fun i => hx i.succ) (fun i => hy i.succ)
        (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hx 0)) (Nat.add_left_cancel he))
    exact (Fin.cons_self_tail x).symm.trans (by rw [h₀,ht,Fin.cons_self_tail])

lemma add (b : ℕ) (x y : Fin n → ℕ) :
    encode b (fun i => x i + y i) = encode b x + encode b y := by
  simp only [encode,add_mul,sum_add_distrib]

lemma cast_inj {x y : ℕ} (hx : x < p) (hy : y < p) (he : (x : ZMod p) = y) : x = y := by
  have e := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at e

def digits (x : Grid n S) (i : Fin n) := (x i).val

def pack (x : Grid n S) := encode (4*S) (digits x)

lemma pack_lt (x : Grid n S) : pack x < (4*S)^n :=
  bound _ fun i => by unfold digits; omega

lemma pack_four_lt (x : Grid n S) : 4 * pack x < (4*S)^n := by
  have h : encode (4*S) (fun i => 4 * digits x i) = 4 * pack x := by
    simp only [pack,encode,mul_sum,mul_assoc]
  rw [← h]
  exact bound _ fun i => Nat.mul_lt_mul_of_pos_left (x i).isLt (by decide)

lemma pack_add_lt (x y : Grid n S) : pack x + pack y < (4*S)^n := by
  have hx := pack_four_lt x
  have hy := pack_four_lt y
  omega

lemma pack_inj : Function.Injective (pack (n := n) (S := S)) := by
  intro x y he
  have h : digits x = digits y := unique _ _ (b := 4*S)
    (fun i => by unfold digits; omega) (fun i => by unfold digits; omega) he
  exact funext fun i => Fin.ext (congrFun h i)

lemma pack_quad (x y z w : Grid n S) (he : pack x + pack y = pack z + pack w) (i : Fin n) :
    ((x i).val : ℤ) + (y i).val = (z i).val + (w i).val := by
  unfold pack at he
  rw [←add,←add] at he
  have h := unique (b := 4*S) (x := fun j => digits x j + digits y j)
    (y := fun j => digits z j + digits w j)
    (fun j => by unfold digits; omega) (fun j => by unfold digits; omega) he
  have e : (x i).val + (y i).val = (z i).val + (w i).val := congrFun h i
  exact_mod_cast e

end Radix

open Radix
variable {n S p : ℕ}

def productEmbedding (n S : ℕ) : GridEmbedding n S (Fin n → ZMod (4*S)) where
  emb := ⟨fun x i => (x i).val,by
    intro x y h
    funext i
    exact Fin.ext (cast_inj (p := 4*S) (by omega) (by omega) (congrFun h i))⟩
  quad := by
    intro x y z w h i
    have e : ((x i).val : ZMod (4*S)) + (y i).val = (z i).val + (w i).val := congrFun h i
    rw [←Nat.cast_add,←Nat.cast_add] at e
    have he := cast_inj (by omega) (by omega) e
    exact_mod_cast he

def primeEmbedding (n S : ℕ) (hp : (4*S)^n ≤ p) : GridEmbedding n S (ZMod p) where
  emb := ⟨fun x => pack x,by
    intro x y h
    exact pack_inj (cast_inj ((pack_lt x).trans_le hp) ((pack_lt y).trans_le hp) h)⟩
  quad := by
    intro x y z w h i
    change (pack x : ZMod p) + pack y = (pack z : ZMod p) + pack w at h
    rw [← Nat.cast_add,← Nat.cast_add] at h
    exact pack_quad x y z w
      (cast_inj ((pack_add_lt x y).trans_le hp) ((pack_add_lt z w).trans_le hp) h) i

#print axioms productEmbedding
#print axioms primeEmbedding
end Cyclic.Orders.Companion
end
