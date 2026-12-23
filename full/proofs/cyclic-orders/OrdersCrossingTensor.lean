import OrdersCrossingPlane

/-! A translation of the second summation variable
separates the alternating phase from a Gram matrix of
bounded functions on the full plane. No half translation
or parity restriction is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)


lemma phase_product (t v : Plane p) (x y : ZMod p) :
    (conj (chi t.2 x) * chi v.2 x) * (conj (chi t.2 y) * chi v.2 y) =
    pairing t v * (conj (chi t.2 (x+t.1+v.1+y-t.1)) * chi v.2 (x+t.1+v.1+y-v.1)) := by
  simp only [pairing,chi,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma wave_product (t v : Plane p) (x y : ZMod p) :
    (waveRow f t x * conj (waveRow f v x)) * (waveRow f t y * conj (waveRow f v y)) =
      pairing t v * (auxiliary f t (x,x+t.1+v.1+y) * conj (auxiliary f v (x,x+t.1+v.1+y))) := by
  simp only [waveRow,auxiliary,map_mul,starRingEnd_self_apply,
    show x+t.1+v.1+y-(x+t.1)=y+v.1 by abel,show x+t.1+v.1+y-(x+v.1)=y+t.1 by abel]
  linear_combination
    f (x+t.1) * conj (f (x+v.1)) * f (y+t.1) * conj (f (y+v.1)) * phase_product t v x y

theorem plane_tensor (t v : Plane p) :
    gramEntry (waveRow f) t v ^ 2 = pairing t v * gramEntry (auxiliary f) t v := by
  unfold gramEntry
  rw [sq,expect_mul,expect_prod,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_translate (x+t.1+v.1) (fun r =>
    auxiliary f t (x,r) * conj (auxiliary f v (x,r))),mul_expect,mul_expect]
  exact expect_congr rfl (fun y _ => wave_product f t v x y)

#print axioms phase_product
#print axioms wave_product
#print axioms plane_tensor

end Cyclic.Orders.Joint.Crossing
end
