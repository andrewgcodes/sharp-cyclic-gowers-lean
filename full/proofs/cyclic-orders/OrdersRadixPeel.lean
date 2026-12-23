import OrdersRadixTransport

/-! Peel a centered digit from an equality modulo the
radix. After the digit is fixed, cancel the common multiplier
in the integers. This works even for repeated prime factors. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}


lemma peel [NeZero p] {x y : ZMod p} {a b t : ℤ}
    (h : digit y + p*b - (digit x + p*a) = (p:ℤ)*t) :
    x = y ∧ b-a = t := by
  have he : ((digit x + p*a : ℤ) : ZMod p) = ((digit y + p*b : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr ⟨t,h⟩
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,add_zero,digit_cast] at he
  subst y
  refine ⟨rfl,mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast NeZero.ne p) ?_⟩
  rw [← h]
  ring

def address (t : Low p × ZMod P) : ℤ := shift t.1 + (p:ℤ)^2*t.2.val

def encode (t : Low p × ZMod P) : ZMod (P*p^2) := address t

lemma address_expansion (z : Low p) (u : ZMod P) :
    address (z,u) = digit (z 0) + p*(digit (z 1) + p*(u.val:ℤ)) := by
  unfold address shift
  ring

theorem encode_injective [NeZero p] [NeZero P] :
    Function.Injective (encode (p:=p) (P:=P)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (address (x,u)) (address (y,v)) (P*p^2)).mp he
  rw [address_expansion,address_expansion,Int.natCast_mul,Int.natCast_pow,
    show (P:ℤ)*p^2*t = p*(p*(P*t)) by ring] at ht
  obtain ⟨h₀,hr⟩ := peel ht
  obtain ⟨h₁,hv⟩ := peel hr
  have hu : ((u.val:ℤ) : ZMod P) = ((v.val:ℤ) : ZMod P) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).mpr ⟨t,hv⟩
  exact Prod.ext (funext (Fin.forall_fin_two.mpr ⟨h₀,h₁⟩)) (by simpa using hu)

#print axioms peel
#print axioms address_expansion
#print axioms encode_injective

end Cyclic.Orders.Joint.Radix
end
