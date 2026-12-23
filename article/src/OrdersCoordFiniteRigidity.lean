import OrdersCoordFiniteOrder

/-! At the first potentially different weight, the difference of two
multiplications is a scalar cocycle on the first group. The common
unit commutators give its required skew values on basis pairs. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Rigidity
open Finset
open scoped Classical
set_option autoImplicit false
variable {d n : ℕ} {G H : Model d} {f : Vec d → Vec d → ℝ}

def gap (G H : Model d) (i : Fin d) (x y : Vec d) : ℝ :=
  G.mul x y i - H.mul x y i

lemma gap_cocycle (i : Fin d)
    (ha : ∀ x y, H.Agree (H.w i) (G.mul x y) (H.mul x y))
    (hc : ∀ j k, G.comm (axis j 1) (axis k 1) = H.comm (axis j 1) (axis k 1)) :
    Cocycle G (gap G H i) := by
  constructor
  · intro x y z
    have hx := H.cross_congr (H.law i) (x := G.mul x y) (x' := H.mul x y)
      (y := z) (y' := z) (ha x y) (fun _ _ => rfl)
    have hz := H.cross_congr (H.law i) (x := x) (x' := x)
      (y := G.mul y z) (y' := H.mul y z) (fun _ _ => rfl) (ha y z)
    simp only [G.assoc,H.assoc,gap] at hx hz ⊢
    linarith only [hx,hz]
  · intro x y hxy
    rw [gap,G.ordered x y hxy,H.ordered x y hxy,sub_self]
  · exact ((continuous_apply i).comp G.continuous_mul).sub
      ((continuous_apply i).comp H.continuous_mul)
  intro j k
  let x := axis j 1
  let y := axis k 1
  have h := H.cross_congr (H.law i)
    (x := H.comm x y) (x' := H.comm x y) (y := G.mul y x) (y' := H.mul y x)
    (fun _ _ => rfl) (ha y x)
  rw [reorder H x y] at h
  change gap G H i x y - gap G H i y x = gap G H i (G.comm x y) (G.mul y x)
  unfold gap
  rw [reorder G x y,show G.comm x y = H.comm x y from hc j k]
  linarith only [h]

theorem mul_ext (G H : Model d)
    (hc : ∀ i j, G.comm (axis i 1) (axis j 1) = H.comm (axis i 1) (axis j 1)) :
    G.mul = H.mul := by
  have h (n : ℕ) (x y : Vec d) : H.Agree n (G.mul x y) (H.mul x y) := by
    induction n generalizing x y with
    | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
    | succ n ih =>
      intro i hi
      have ha : ∀ a b, H.Agree (H.w i) (G.mul a b) (H.mul a b) :=
        fun a b j hj => ih a b j (by omega)
      exact sub_eq_zero.mp ((gap_cocycle i ha hc).vanish x y)
  exact funext fun x => funext fun y => funext fun i =>
    h (H.w i + 1) x y i (Nat.lt_succ_self _)

theorem model_ext (hs : G.step = H.step) (hw : G.w = H.w)
    (hc : ∀ i j, G.comm (axis i 1) (axis j 1) = H.comm (axis i 1) (axis j 1)) :
    G = H := by
  have hm := mul_ext G H hc
  cases G
  cases H
  cases hs
  cases hw
  cases hm
  rfl

#print axioms gap_cocycle
#print axioms mul_ext
#print axioms model_ext
end Cyclic.Orders.Nil.Lower.Rigidity
