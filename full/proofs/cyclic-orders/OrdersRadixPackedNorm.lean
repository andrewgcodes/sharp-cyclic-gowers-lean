import OrdersRadixTernary

/-! Extend a function from the product of the low and high
coordinates to the packed cyclic group. Narrow low support
preserves the Gowers norm at every order. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}


variable [NeZero p] [NeZero P]

theorem pack_ternary {x y z : Low p × ZMod P}
    (hx : Narrow x.1) (hy : Narrow y.1) (hz : Narrow z.1) :
    packing p P (x+y-z) = packing p P x + packing p P y - packing p P z := by
  have he (t : Low p × ZMod P) : packing p P t = highHom p P t.2 + shift t.1 :=
    packing_apply t.1 t.2
  simp only [he,Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,map_sub,
    map_add,shift_ternary hx hy hz,Int.cast_sub,Int.cast_add]
  abel

def pack (f : Low p × ZMod P → ℂ) : ZMod (P*p^2) → ℂ := f ∘ (packing p P).symm

lemma pack_apply (f : Low p × ZMod P → ℂ) (t : Low p × ZMod P) :
    pack f (packing p P t) = f t := by
  rw [pack,Function.comp_apply,Equiv.symm_apply_apply]

theorem pack_preserves {f : Low p × ZMod P → ℂ} (hf : ∀ t, f t ≠ 0 → Narrow t.1) :
    Preserves (packing p P) (pack f) := by
  intro x y z hx hy hz
  rw [pack_apply] at hx hy hz
  exact pack_ternary (hf x hx) (hf y hy) (hf z hz)

theorem pack_norm {f : Low p × ZMod P → ℂ} (hf : ∀ t, f t ≠ 0 → Narrow t.1) (d : ℕ) :
    U d (pack f) = U d f := by
  rw [← (pack_preserves hf).norm_eq d,show pack f ∘ packing p P = f from funext (pack_apply f)]

#print axioms pack_ternary
#print axioms pack_apply
#print axioms pack_preserves
#print axioms pack_norm

end Cyclic.Orders.Joint.Radix
end
