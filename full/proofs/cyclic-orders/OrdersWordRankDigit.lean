import OrdersReturnProb
import DenomExactBox

/-! Positive digit expansions on a finite list. A collision
between two layers puts a small positive multiple of the extra
generator into the old signed progression. -/
noncomputable section
namespace Cyclic.Orders.Joint.Packing
open Finset Sharp
open Cube (pr)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n k m t a : ℕ} {V X : Type} [AddCommGroup V]


abbrev Digits (n d : ℕ) := Fin d → Fin (2^n)

def number (P : Fin d → V) (w : Digits n d) := ∑ j, (w j).val • P j

def Multiple (n : ℕ) (P : Fin d → V) (x : V) : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2^n ∧ IBox n P (b • x)

lemma split (P : Fin d → V) (x : V) (u : Digits n (d+1)) :
    number (Fin.cons x P) u = (u 0).val • x + number P (Fin.tail u) := by
  rw [number,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

lemma distance (P : Fin d → V) (u v : Digits n d) :
    IBox n P (number P v - number P u) := by
  refine ⟨fun i => ((v i).val:ℤ) - (u i).val,?_,?_⟩
  · intro i
    change ((↑(v i).val:ℤ) - ↑(u i).val).natAbs ≤ 2^n
    have h := (v i).isLt
    have h' := (u i).isLt
    omega
  simp only [number,ev,sub_smul,natCast_zsmul,sum_sub_distrib]

theorem collision (P : Fin d → V) (x : V) {u v : Digits n (d+1)}
    (he : number (Fin.cons x P) u = number (Fin.cons x P) v)
    (hu : (v 0).val < (u 0).val) : Multiple n P x := by
  rw [split,split] at he
  refine ⟨(u 0).val - (v 0).val,by omega,(Nat.sub_le _ _).trans (u 0).isLt.le,?_⟩
  have h : ((u 0).val - (v 0).val) • x = number P (Fin.tail v) - number P (Fin.tail u) := by
    rw [sub_nsmul x hu.le,← sub_eq_add_neg]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  rw [h]
  exact distance _ _ _

#print axioms collision
end Cyclic.Orders.Joint.Packing
end
