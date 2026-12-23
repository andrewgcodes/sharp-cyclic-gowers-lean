import OrdersRadixMarkedPhase

/-! All Cartesian crossings in the support suffice. The
frequency may take values in any cyclic group and the low
inputs may come from different finite abelian groups. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Cube (pr)
variable {I : Type} [AddCommGroup I] [NeZero P]


open Return.Product (Freiman)
open Coefficients.Grid (grid slot_eq affine_of_freiman)
variable {G : Fin s → Type} [∀ i, AddCommGroup (G i)]
  {D : (∀ i, G i) → Prop} {β : (∀ i, G i) → ZMod P}

theorem good_grid (hb : Freiman D β) (a : Params (s+2) (∀ i, G i))
    (ha : ∀ w, D (grid a w)) : good D β a := by
  constructor
  · intro w
    rw [slot_eq]
    exact ha _
  apply highPhase_one
  simp only [slot_eq]
  exact Coefficients.Grid.diagonal (affine_of_freiman hb a ha)

variable [∀ i, Fintype (G i)]

theorem grid_moment (hb : Freiman D β) :
    (pr D)^(2^((s+2)*s)) ≤ U (s+2) (markedPhase D β) ^ (2^(s+2)) := by
  rw [marked_moment (by omega : 0 < s+2)]
  exact (Coefficients.Grid.mass (k:=s+2) D).trans (Cube.pr_mono (good_grid hb))

theorem grid_norm (hs : 1 ≤ s) (hb : Freiman D β) :
    (pr D)^(2^((s+2)*(s-1))) ≤ U (s+2) (markedPhase D β) := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg (Cube.pr_range _).1 _) (U_nonneg _ _)
    (show (2:ℕ)^(s+2) ≠ 0 by positivity)).mp
  rw [← pow_mul,← pow_add,show (s+2)*(s-1)+(s+2) = (s+2)*s by
    rw [← Nat.mul_succ,show (s-1).succ = s by omega]]
  exact grid_moment hb

#print axioms good_grid
#print axioms grid_moment
#print axioms grid_norm

end Cyclic.Orders.Joint.Radix
end
