import SharpDenomBalanceCross

/-! Recover the group law from the weights and unit commutators. Work
in the ambient coordinates so that equality of the weight functions
never requires transporting an indexed layer between two models. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

namespace Rigidity

def piece (k : ℕ) (x : Vec d) := lift G k (part G k x)
def err (x y : Vec d) : Vec d := G.mul x y - (x+y)

theorem decomposition (x y : Vec d) :
    err G x y = err G (piece G 1 x) (piece G 1 y) + err G (piece G 2 x) (piece G 1 y) := by
  have he (a b : Horiz G) (u v : Middle G) (z w : Top G) :
      err G (point G a u z) (point G b v w) =
        err G (s G a) (s G b) + err G (lift G 2 u) (s G b) := by
    rw [err,err,err,mul_point,s_mul_s,middle_mul_s]
    simp only [point,s,V,map_sub,map_add,map_neg]
    abel
  rw [← point_parts G x,← point_parts G y,he]
  simp only [piece,part_one,part_two,s]

theorem err_assoc (x y z : Vec d) :
    err G x y + err G (G.mul x y) z = err G y z + err G x (G.mul y z) := by
  simp only [err,G.assoc]
  abel

theorem reorder (x y : Vec d) : G.mul x y = G.mul (G.comm x y) (G.mul y x) := by
  rw [Model.comm,G.inv_mul_cancel_right]

theorem reverse_mixed {i j : Fin d} (hi : G.w i = 2) (hj : G.w j = 1) :
    G.mul (axis i 1) (axis j 1) =
      G.comm (axis i 1) (axis j 1) + (axis j 1 + axis i 1) := by
  have hji : j ≤ i := le_of_not_gt fun h => by have := G.sorted h.le; omega
  have hl := G.level_comm (G.axis_level i 1) (G.axis_level j 1)
  rw [hi,hj] at hl
  rw [reorder,ordered_axis G hji]
  funext k
  exact G.mul_low hl (G.level_one _) k (by have := G.degree k; omega)

theorem err_first (x y : Vec d) :
    piece G 1 (G.mul x y) = piece G 1 (x+y) := by
  rw [piece,piece,first_mul,map_add (part G 1)]

theorem err_correction {i : Fin d} {x x' y y' : Vec d}
    (hx : G.Agree (G.w i) x x') (hy : G.Agree (G.w i) y y') :
    err G x y i = err G x' y' i :=
  G.cross_congr (G.law i) hx hy

structure Same (H : Model d) : Prop where
  weight : G.w = H.w
  comm : ∀ i j, G.comm (axis i 1) (axis j 1) = H.comm (axis i 1) (axis j 1)

namespace Same
variable {G} {H : Model d} (h : Same G H)
include h

theorem piece_eq (k : ℕ) (x : Vec d) : piece G k x = piece H k x := by
  funext i
  rw [piece,piece,lift_part,lift_part,h.weight]

theorem mixed (x : Middle G) (y : Horiz G) :
    err G (lift G 2 x) (lift G 1 y) = err H (lift G 2 x) (lift G 1 y) := by
  funext i
  have hs : Cross G.w (H.w i) (fun a b => H.mul a b i - (a i + b i)) :=
    h.weight.symm ▸ H.law i
  obtain ⟨A,hA⟩ := cross_bilinear G (G.law i) (a:=2) (b:=1) (G.degree i)
  obtain ⟨L,hL⟩ := cross_bilinear G hs (a:=2) (b:=1) (H.degree i)
  have he (j k) : A (axis j 1) (axis k 1) = L (axis j 1) (axis k 1) := by
    have hj := (place G 2 j).property
    have hk := (place G 1 k).property
    rw [hA,hL,lift_axis,lift_axis,reverse_mixed G hj hk,
      reverse_mixed H (show H.w (place G 2 j).val = 2 by rw [← h.weight,hj])
        (show H.w (place G 1 k).val = 1 by rw [← h.weight,hk]),h.comm]
  change G.mul _ _ i - (_ + _) = H.mul _ _ i - (_ + _)
  rw [← hA,← hL,← unit_expansion x,← unit_expansion y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,he]

theorem difference (x y : Vec d) :
    err G x y - err H x y =
      err G (piece G 1 x) (piece G 1 y) - err H (piece G 1 x) (piece G 1 y) := by
  rw [decomposition G x y,decomposition H x y,← h.piece_eq 1 x,← h.piece_eq 1 y,
    ← h.piece_eq 2 x]
  have he : err G (piece G 2 x) (piece G 1 y) = err H (piece G 2 x) (piece G 1 y) :=
    h.mixed _ _
  rw [he,add_sub_add_right_eq_sub]

theorem vertical {x : Vec d} (hx : G.level 2 x) (y : Vec d) : G.mul x y = H.mul x y := by
  have hz : piece G 1 x = 0 := by
    funext j
    rw [piece,lift_part]
    split
    next hj => exact hx j (by omega)
    next => rfl
  have he := h.difference x y
  rw [hz] at he
  simpa [err,sub_eq_zero] using he

theorem unit (i j : Fin d) : G.mul (axis i 1) (axis j 1) = H.mul (axis i 1) (axis j 1) := by
  rcases le_total i j with hij|hji
  · rw [ordered_axis G hij,ordered_axis H hij]
  · rw [reorder G,reorder H,ordered_axis G hji,ordered_axis H hji,
      h.vertical (G.level_comm (G.level_one _) (G.level_one _)),h.comm]

theorem cocycle (i : Fin d) (ha : ∀ x y, H.Agree (H.w i) (G.mul x y) (H.mul x y)) :
    OrderedCocycle (fun x y => (err G x y - err H x y) i) := by
  constructor
  · intro x y z
    have he₁ : err H (G.mul x y) z i = err H (H.mul x y) z i :=
      err_correction H (ha x y) (fun _ _ => rfl)
    have he₂ : err H x (G.mul y z) i = err H x (H.mul y z) i :=
      err_correction H (fun _ _ => rfl) (ha y z)
    have h₁ := h.difference (G.mul x y) z
    have h₂ := h.difference x (G.mul y z)
    rw [err_first,← h.difference] at h₁ h₂
    rw [← h₁,← h₂]
    simp only [Pi.sub_apply,he₁,he₂]
    have hG := congrFun (err_assoc G x y z) i
    have hH := congrFun (err_assoc H x y z) i
    simp only [Pi.add_apply] at hG hH
    linarith only [hG,hH]
  · intro x y hxy
    simp only [err,G.ordered x y hxy,H.ordered x y hxy,sub_self,Pi.zero_apply]
  · exact (continuous_apply i).comp
      ((G.continuous_mul.sub (continuous_fst.add continuous_snd)).sub
       (H.continuous_mul.sub (continuous_fst.add continuous_snd)))

theorem mul : G.mul = H.mul := by
  suffices ∀ n, ∀ x y, H.Agree n (G.mul x y) (H.mul x y) by
    funext x y i
    exact this (H.w i + 1) x y i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro x y i hi
    have hc := h.cocycle i (fun u v j hj => ih u v j (by omega))
    have hz := hc.zero (fun j k => by simp [err,h.unit j k]) x y
    simpa [err,sub_eq_zero] using hz

end Same

theorem model_ext {G H : Model d} (hw : G.w = H.w)
    (hc : ∀ i j, G.comm (axis i 1) (axis j 1) = H.comm (axis i 1) (axis j 1)) :
    G = H := by
  have hm := (Same.mk hw hc).mul
  cases G
  cases H
  cases hw
  cases hm
  rfl

#print axioms Same.mixed
#print axioms Same.cocycle
#print axioms model_ext
end Rigidity
end Cyclic.Sharp.Balance
end
