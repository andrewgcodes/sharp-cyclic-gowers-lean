import OrdersControlExactFourDefs
import OrdersUnitsNearFourQuad
import OrdersApexNearFourGroup

/-! A single last row suffices for an arbitrary sum of monomials.
Each auxiliary quadratic coordinate records one ordered pair. The
quadratic specialization has no such auxiliary coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
variable {r : ℕ} {Y : Type}

inductive Row (r : ℕ) (Y : Type)
  | base
  | x (i : Fin r)
  | slot2 (i : Y)
  | last
  deriving DecidableEq, Fintype

open Row

structure Shape (r : ℕ) (Y : Type) where
  l : Y → Fin r
  rgt : Y → Fin r

def degree : Row r Y → ℕ
  | base => 0
  | x _ => 1
  | slot2 _ => 2
  | last => 3

namespace Shape
variable (S : Shape r Y)
def edge : Row r Y → Row r Y → Prop
  | x _, base => True
  | slot2 _, base => True
  | slot2 i, x j => j = S.l i ∨ j = S.rgt i
  | last, base | last, x _ | last, slot2 _ => True
  | _, _ => False

def pat : Pattern (Row r Y) where
  wt := degree
  bound i := by cases i <;> simp [degree]
  edge := S.edge
  mark _ _ := False
  drop := by intro i j;cases i <;> cases j <;> simp [degree,edge]
  trans := by intro i j k;cases i <;> cases j <;> cases k <;> simp [edge]
  sub h := h.elim
  left _ h := h.elim
  right h _ := h.elim

def code : Fin r ⊕ (Y × Option Bool) ⊕ Row r Y → Row r Y × Row r Y
  | .inl i => (x i,base)
  | .inr (.inl (i,none)) => (slot2 i,base)
  | .inr (.inl (i,some true)) => (slot2 i,x (S.l i))
  | .inr (.inl (i,some false)) => (slot2 i,x (S.rgt i))
  | .inr (.inr i) => (last,i)

lemma edge_code (q : S.pat.Edge) : ∃ i, S.code i = q.val := by
  rcases q with ⟨⟨i,j⟩,h⟩
  change S.edge i j at h
  cases i with
  | base => cases j <;> contradiction
  | x i => cases j <;> try contradiction
           exact ⟨.inl i,rfl⟩
  | last => exact ⟨.inr (.inr j),rfl⟩
  | slot2 i =>
    cases j with
    | base => exact ⟨.inr (.inl (i,none)),rfl⟩
    | x j =>
      change j = S.l i ∨ j = S.rgt i at h
      rcases h with rfl|rfl
      · exact ⟨.inr (.inl (i,some true)),rfl⟩
      exact ⟨.inr (.inl (i,some false)),rfl⟩
    | _ => contradiction

def bij : Row r Y ≃ Unit ⊕ Fin r ⊕ Y ⊕ Unit where
  toFun
    | base => .inl ()
    | x i => .inr (.inl i)
    | slot2 j => .inr (.inr (.inl j))
    | last => .inr (.inr (.inr ()))
  invFun
    | .inl _ => base
    | .inr (.inl i) => x i
    | .inr (.inr (.inl j)) => slot2 j
    | .inr (.inr (.inr _)) => last
  left_inv := by intro i; cases i <;> rfl
  right_inv := by rintro (_|(_|(_|_))) <;> rfl

variable [Fintype Y]
lemma card : Fintype.card (Row r Y) = 2 + r + Fintype.card Y := by
  rw [Fintype.card_congr bij]
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  omega

lemma dim : S.pat.dim 1 ≤ 2+2*r+4*Fintype.card Y := by
  choose f hf using S.edge_code
  have hn := Fintype.card_le_of_injective f (fun a b h =>
    Subtype.ext ((hf a).symm.trans ((congrArg S.code h).trans (hf b))))
  rw [S.pat.dim_eq]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,card] at hn
  omega

end Shape
#print axioms Shape.dim
end Primitive
end Cyclic.Orders.NearFour.Exact
end
