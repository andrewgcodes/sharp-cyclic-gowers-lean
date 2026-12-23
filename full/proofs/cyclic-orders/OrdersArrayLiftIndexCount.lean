import OrdersArrayLiftIndex

/-! The multiset indexing of a layer is bijective with
the actual monomial coefficient indexing, including the
constant monomial. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Finsupp (degree)


lemma multiset_degree (s : Multiset (Fin m)) : degree s.toFinsupp = s.card := by
  rw [← exponent_size,Multiset.toFinsupp_toMultiset]

lemma slotKey_degree (z : Slots w k m i) : degree (slotKey z).2 = z.1.val :=
  (multiset_degree (z.2.1 : Multiset (Fin m))).trans z.2.1.property

lemma slotKey_injective : Function.Injective (slotKey (w:=w) (k:=k) (m:=m) (i:=i)) := by
  intro a b he
  have hd : a.1 = b.1 := Fin.ext (by rw [← slotKey_degree a,← slotKey_degree b,he])
  obtain ⟨j,u,x⟩ := a
  obtain ⟨l,v,y⟩ := b
  change j = l at hd
  subst l
  have hxy : x = y := Subtype.ext (congrArg Prod.fst he)
  have huv : u = v := Sym.ext (Multiset.toFinsupp.injective (congrArg Prod.snd he))
  rw [hxy,huv]

def slotEquiv (hw : ∀ a, w a ≤ k) : Coeff w m i ≃ Slots w k m i where
  toFun := encode hw
  invFun z := ⟨slotKey z,by rw [slotKey_degree]; exact z.2.2.property⟩
  left_inv a := Subtype.ext (encode_key hw a)
  right_inv z := slotKey_injective (encode_key hw _)

theorem coeff_count (hw : ∀ a, w a ≤ k) :
    Nat.card (Coeff w m i) =
      ∑ j : Fin (k-i+1), (m+j.val-1).choose j.val * Fintype.card (Layer w (i+j.val)) := by
  rw [Nat.card_congr (slotEquiv (m:=m) (i:=i) hw),Nat.card_eq_fintype_card,slots_card]

theorem profile.coeff (h : profile w k A n) (hw : ∀ a, w a ≤ k)
    (hn : 1 ≤ n) (hm : m ≤ A*n) (hi : 1 ≤ i) (hik : i ≤ k) :
    Nat.card (Coeff w m i) ≤ layerCost k A*n^(k-i) := by
  rw [Nat.card_congr (slotEquiv (m:=m) (i:=i) hw),Nat.card_eq_fintype_card]
  exact h.slots hn hm hi hik

#print axioms multiset_degree
#print axioms slotKey_degree
#print axioms slotKey_injective
#print axioms coeff_count
#print axioms profile.coeff

end Cyclic.Orders.Joint.ArrayLift
end
