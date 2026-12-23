import OrdersChartCandidate

/-! Recover the side scale after the extra shrink for testing
a positive fraction of box samples. The shrink and the returned
order depend only on the testing density and dimension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Rectify (Within Long Admissible)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Cyclic.Orders.Joint.Plane (Both represents slant diff)
open Catalogue (Edge Pair Index rate)
open Cube (pr)
variable [NeZero p] {Z : ZMod p → Vec r}
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop} {J m : ℕ}
    {P : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → G}
    {U V : ZMod p → Coeff r → G}
    {F Y : ZMod p → Coeff r →+ G} {ref : Coeff r → ZMod p}

namespace Data
variable (A : Data n K C Z)
open Catalogue (narrow)

def divisor (r J : ℕ) := 2*(J+1)*r*J
def margin (J : ℕ) (i : Fin r) := 1000*r*(A.weight i / divisor r J)

theorem inner_side (i : Fin r) :
    narrow (shifts K C A.axis) i = 1000*r*A.weight i := by
  have hr : 0 < 1000*r := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero
    (by have := i.isLt; omega))
  simp only [narrow,Rectify.inner,shifts,Fintype.card_fin,Nat.mul_div_cancel_left _ hr,weight]

theorem margin_bound (J : ℕ) (i : Fin r) :
    2*(J+1)*Fintype.card (Fin r)*(J*A.margin J i) ≤ narrow (shifts K C A.axis) i := by
  rw [Fintype.card_fin,A.inner_side,margin]
  refine le_trans ?_ (Nat.mul_le_mul_left (1000*r) (Nat.mul_div_le (A.weight i) (divisor r J)))
  unfold divisor
  exact le_of_eq (by ring)

theorem margin_large (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hJ : 1 ≤ J) (hk : J+1 ≤ K) (i : Fin r) :
    1 ≤ inner (A.margin J) i ∧ A.weight i ≤ 2*divisor r J*inner (A.margin J) i := by
  have hr' : 0 < r := Nat.pos_of_ne_zero (by have := i.isLt;omega)
  have h₀ : 0 < divisor r J := by unfold divisor;positivity
  have h₁ : divisor r J ≤ K^4 := by
    unfold divisor
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hK hk) (show r ≤ K by omega)) (show J ≤ K by omega))
    exact le_of_eq (by ring)
  have hh := wide hK hC A.pos i
  rw [levels] at hh
  have h₂ : divisor r J ≤ A.weight i :=
    h₁.trans ((Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 4 ≤ 2*11)).trans
      ((pow_mul _ _ _).le.trans hh))
  have e : inner (A.margin J) i = A.weight i / divisor r J := by
    rw [Rectify.inner,margin,Fintype.card_fin,Nat.mul_div_cancel_left _ (by positivity)]
  rw [e]
  have h₃ : 1 ≤ A.weight i / divisor r J := Nat.div_pos h₂ h₀
  have h₄ := Nat.mod_lt (A.weight i) h₀
  have h₅ := Nat.mod_add_div (A.weight i) (divisor r J)
  have h₆ := Nat.le_mul_of_pos_right (divisor r J) h₃
  rw [mul_assoc]
  omega

#print axioms margin_large
end Data
end Cyclic.Orders.Joint.Chart
end
