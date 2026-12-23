import OrdersArrayLiftProfile
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight

/-! A coordinate is indexed by the old letter and an
ordinary monomial in the sample variables. Its new weight is
the old weight minus the total degree of that monomial. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Finsupp (degree)


abbrev Exponent (m : ℕ) := Fin m →₀ ℕ

abbrev Coeff (w : Fin d → ℕ) (m i : ℕ) :=
  {a : Fin d × Exponent m // i + degree a.2 ≤ w a.1}

def slotKey (z : Slots w k m i) : Fin d × Exponent m :=
  (z.2.2.val,Multiset.toFinsupp (z.2.1 : Multiset (Fin m)))

lemma exponent_size (c : Exponent m) :
    c.toMultiset.card = degree c := by
  rw [Finsupp.card_toMultiset]
  rfl

def encode (hw : ∀ a, w a ≤ k) (a : Coeff w m i) : Slots w k m i :=
  let j := degree a.val.2
  have h : i + j ≤ w a.val.1 := a.property
  ⟨⟨j,by have := hw a.val.1; omega⟩,
    Sym.mk a.val.2.toMultiset (exponent_size _),⟨a.val.1,h⟩⟩

theorem encode_key (hw : ∀ a, w a ≤ k) (a : Coeff w m i) :
    slotKey (encode hw a) = a.val := by
  exact Prod.ext rfl (Finsupp.toMultiset_toFinsupp _)

theorem encode_injective (hw : ∀ a, w a ≤ k) :
    Function.Injective (encode (m:=m) (i:=i) hw) := by
  intro a b he
  apply Subtype.ext
  rw [← encode_key hw a,← encode_key hw b,he]

#print axioms exponent_size
#print axioms encode_key
#print axioms encode_injective

end Cyclic.Orders.Joint.ArrayLift
end
