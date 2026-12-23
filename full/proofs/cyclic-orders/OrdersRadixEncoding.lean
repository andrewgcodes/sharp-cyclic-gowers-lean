import OrdersRadixPeel

/-! The full product has the same size as the packed
cyclic group. The high digit is an additive embedding, while
the two low digits use their chosen centered section. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}


lemma encode_bijective [NeZero p] [NeZero P] :
    Function.Bijective (encode (p:=p) (P:=P)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨encode_injective,?_⟩
  simp only [Fintype.card_prod,Low,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.mul_comm _ _

def packing (p P : ℕ) [NeZero p] [NeZero P] : (Low p × ZMod P) ≃ ZMod (P*p^2) :=
  Equiv.ofBijective encode encode_bijective

def high (p : ℕ) (v : ZMod P) : ZMod (P*p^2) := (p:ZMod (P*p^2))^2 * v.val

lemma packing_apply [NeZero p] [NeZero P] (z : Low p) (v : ZMod P) :
    packing p P (z,v) = high p v + shift z := by
  change ((shift z + (p:ℤ)^2*v.val : ℤ) : ZMod (P*p^2)) = _
  push_cast
  exact add_comm _ _

theorem high_add [NeZero P] (p : ℕ) (u v : ZMod P) :
    high p (u+v) = high p u + high p v := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((u+v).val:ℤ)
    (u.val + (v.val:ℤ)) P).mp (by simp)
  have he : (((p:ℤ)^2*(u+v).val : ℤ) : ZMod (P*p^2)) =
      (((p:ℤ)^2*(u.val+(v.val:ℤ)) : ℤ) : ZMod (P*p^2)) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    refine ⟨k,?_⟩
    push_cast
    linear_combination (p:ℤ)^2 * hk
  simpa only [high,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_add,mul_add] using he

def highHom (p P : ℕ) [NeZero P] : ZMod P →+ ZMod (P*p^2) where
  toFun := high p
  map_zero' := by simp [high]
  map_add' := high_add p

#print axioms encode_bijective
#print axioms packing_apply
#print axioms high_add

end Cyclic.Orders.Joint.Radix
end
