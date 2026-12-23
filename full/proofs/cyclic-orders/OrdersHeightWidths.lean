import OrdersHeightSelected

/-! Count all unary positions, including the constant and
clock, using the common list and both lift lists in every
opposite pair. Count the two sets of pair outputs separately. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset Gowers
open Gowers.Glue (unit X)
open NearFour (Freiman)
open Response (Point Separate3 toSteps Sheet)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n A L b t : ℕ}
variable {S : Sheet p} {T : Point (ZMod p) → Prop} {r s k : ℕ}


def unaryWidth (S : Sheet p) := 2 + S.d + ∑ i : Fin 3,
  ((S.old i).a + (S.old i).b + (S.slope i).lower.a + (S.slope i).lower.b)

def oppositeWidth (S : Sheet p) := ∑ i : Fin 3, (S.oldWidth i + S.newWidth i)

def width (S : Sheet p) := S.q + S.a + unaryWidth S * oppositeWidth S + (oppositeWidth S)^2

theorem unary_bound [NeZero p] (h : S.Bounded T n r s k) :
    unaryWidth S ≤ 2 + 13*n := by
  have hu (i : Fin 3) :
      (S.old i).a + (S.old i).b + (S.slope i).lower.a + (S.slope i).lower.b ≤ 4*n := by
    have ha := (h.oldOK i).1.size
    have hb := (h.oldOK i).2.1.size
    have hc := (h.newOK i).1.size
    have hd := (h.newOK i).2.1.size
    omega
  have hh := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  unfold unaryWidth
  have hd := h.size.1
  omega

theorem opposite_bound [NeZero p] (h : S.Bounded T n r s k) :
    oppositeWidth S ≤ 6*r := by
  have hh := sum_le_sum (s:=univ) (fun i _ => h.size.2 i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  unfold oppositeWidth
  omega

theorem width_bound [NeZero p] (h : S.Bounded T n r s k) :
    width S ≤ s+k+(2+13*n)*(6*r)+(6*r)^2 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.topRank h.wordRank)
    (Nat.mul_le_mul (unary_bound h) (opposite_bound h)))
    (Nat.pow_le_pow_left (opposite_bound h) 2)

#print axioms unary_bound
#print axioms opposite_bound
#print axioms width_bound

end Cyclic.Orders.Joint.Height
end
