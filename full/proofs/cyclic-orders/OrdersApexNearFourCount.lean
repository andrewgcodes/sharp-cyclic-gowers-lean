import OrdersApexNearFourDefs

/-! A slot at site zero represents an arbitrary permitted entry.
At every other site only marked entries are stored. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical
set_option autoImplicit false

namespace Pattern
variable {ι : Type} (P : Pattern ι) (m : ℕ) [NeZero m]

def splitSlot : P.Slot m ≃ P.Edge ⊕ ({t : Fin m // t ≠ 0} × P.Marked) where
  toFun q := if h : q.val.1 = 0 then .inl ⟨q.val.2,q.property.1⟩
    else .inr (⟨q.val.1,h⟩,⟨q.val.2,q.property.2.resolve_right h⟩)
  invFun
    | .inl e => ⟨(0,e.val),e.property,Or.inr rfl⟩
    | .inr (t,e) => ⟨(t.val,e.val),P.sub e.property,Or.inl e.property⟩
  left_inv := by
    rintro ⟨⟨t,i,j⟩,h⟩
    by_cases ht : t = 0
    · subst t; simp
    simp [ht]
  right_inv := by
    rintro (q|⟨t,e⟩)
    · simp
    simp [t.property]

theorem dim_eq [Fintype ι] : P.dim m = Fintype.card P.Edge + (m-1)*Fintype.card P.Marked := by
  have hn : Fintype.card {t : Fin m // t ≠ 0} = m-1 := by
    simp
  rw [dim,Fintype.card_congr (P.splitSlot m),Fintype.card_sum,Fintype.card_prod,hn]

end Pattern

namespace Letter
variable {r s : ℕ}

def code : Letter r s ≃ Unit ⊕ Fin r ⊕ Fin s ⊕ (Fin r × Fin r) ⊕ Unit where
  toFun
    | base => .inl ()
    | x i => .inr (.inl i)
    | y i => .inr (.inr (.inl i))
    | pair i j => .inr (.inr (.inr (.inl (i,j))))
    | last => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl _ => base
    | .inr (.inl i) => x i
    | .inr (.inr (.inl i)) => y i
    | .inr (.inr (.inr (.inl (i,j)))) => pair i j
    | .inr (.inr (.inr (.inr _))) => last
  left_inv := by intro i; cases i <;> rfl
  right_inv := by rintro (_|(_|(_|(⟨i,j⟩|_)))) <;> rfl

theorem card (r s : ℕ) : Fintype.card (Letter r s) = 2+r+s+r*r := by
  rw [Fintype.card_congr code]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  omega

private lemma bound {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} [DecidablePred p]
    (f : B → A) (h : ∀ x, p x → ∃ i, f i = x) : Fintype.card {x // p x} ≤ Fintype.card B := by
  choose c hc using fun x : {a // p a} => h x.val x.property
  exact Fintype.card_le_of_injective c (fun x y he =>
    Subtype.ext ((hc x).symm.trans ((congrArg f he).trans (hc y))))

def markedCode : Fin s ⊕ Option (Fin r) → Letter r s × Letter r s
  | .inl i => (y i,base)
  | .inr none => (last,base)
  | .inr (some i) => (last,x i)

theorem marked (r s : ℕ) : Fintype.card (shear r s).Marked ≤ r+s+1 := by
  refine (bound (markedCode (r := r) (s := s)) ?_).trans ?_
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [shear,mark] <;> intro hm <;> try contradiction
    · rename_i i; exact ⟨.inl i,rfl⟩
    · exact ⟨.inr none,rfl⟩
    · rename_i i; exact ⟨.inr (some i),rfl⟩
  simp only [Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  omega

abbrev EdgeCode (r s : ℕ) :=
  Fin r ⊕ (Fin s × Option (Fin r)) ⊕ ((Fin r × Fin r) × Option Bool) ⊕ Letter r s

def edgeCode : EdgeCode r s → Letter r s × Letter r s
  | .inl i => (x i,base)
  | .inr (.inl (j,none)) => (y j,base)
  | .inr (.inl (j,some i)) => (y j,x i)
  | .inr (.inr (.inl ((i,j),none))) => (pair i j,base)
  | .inr (.inr (.inl ((i,j),some false))) => (pair i j,x i)
  | .inr (.inr (.inl ((i,j),some true))) => (pair i j,x j)
  | .inr (.inr (.inr a)) => (last,a)

lemma covers (i a : Letter r s) (h : edge i a) : ∃ u, edgeCode u = (i,a) := by
  cases i with
  | base => cases a <;> contradiction
  | x i =>
    cases a <;> try contradiction
    exact ⟨.inl i,rfl⟩
  | y i =>
    cases a with
    | base => exact ⟨.inr (.inl (i,none)),rfl⟩
    | x j => exact ⟨.inr (.inl (i,some j)),rfl⟩
    | _ => contradiction
  | pair i j =>
    cases a with
    | base => exact ⟨.inr (.inr (.inl ((i,j),none))),rfl⟩
    | x l =>
      rcases h with rfl|rfl
      · exact ⟨.inr (.inr (.inl ((l,j),some false))),rfl⟩
      · exact ⟨.inr (.inr (.inl ((i,l),some true))),rfl⟩
    | _ => contradiction
  | last => exact ⟨.inr (.inr (.inr a)),rfl⟩

theorem edges (r s : ℕ) :
    Fintype.card (shear r s).Edge ≤ r+s*(r+1)+3*r*r+(2+r+s+r*r) := by
  refine (bound (edgeCode (r := r) (s := s)) (fun x h => covers x.1 x.2 h)).trans_eq ?_
  simp only [EdgeCode,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool,card]
  ring

end Letter
theorem shear_dim (r s m : ℕ) [NeZero m] :
    (shear r s).dim m ≤ 4*(r+s+1)^2 + m*(r+s+1) := by
  rw [Pattern.dim_eq]
  refine Nat.add_le_add ((Letter.edges r s).trans ?_)
    (Nat.mul_le_mul (Nat.sub_le _ _) (Letter.marked r s))
  nlinarith [Nat.zero_le (s*s),Nat.zero_le (r*s)]

#print axioms Pattern.dim_eq
#print axioms Letter.marked
#print axioms Letter.edges
#print axioms shear_dim
end Cyclic.Orders.NearFour
end
