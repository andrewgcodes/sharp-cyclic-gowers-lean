import OrdersScaledTripleFibre

/-! Compare the three independent input words to a
common horizontal reference. The error and the coefficient
bound do not depend on the actual linear readouts. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open Drop (Trio)
open NearFour.Exact
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D q L N B : ℕ}
variable {w : Formal (ZMod p)} {R : Charts π cover E j k}
variable {t t' : Trio (ZMod p)} {u v z h : Formal (ZMod p)}


def Compatible (R : Charts π cover E j k) (D : ℕ) (t : Trio (ZMod p)) :=
  (R.live t.1).q ∣ D ∧ (R.live t.2.1).q ∣ D ∧ (R.live t.2.2).q ∣ D

def pay (F : ZMod p → ZMod p → G) (t : Trio (ZMod p)) (u v z : Formal (ZMod p)) :=
  u.eval (F t.1) + v.eval (F t.2.1) + z.eval (F t.2.2)

lemma gap_word {X : Type} [Fintype X] {u v : Formal X}
    (hu : u.length ≤ 2^l) (hv : v.length ≤ 2^b) :
    (u-v).length ≤ 2^(l+b+1) := by
  rw [pow_succ,mul_two]
  exact (u.length_sub v).trans (Nat.add_le_add
    (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (hv.trans (Nat.pow_le_pow_right (by decide) (by omega))))

theorem differences (ht : Compatible R D t) (hD : D ≤ 2^a)
    (hu : u.length ≤ 2^l) (hv : v.length ≤ 2^l) (hz : z.length ≤ 2^l)
    (hh : h.length ≤ 2^b)
    (eu : u.eval id = h.eval id) (ev : v.eval id = h.eval id) (ez : z.eval id = h.eval id) :
    NearBox π (2^(a+(l+b+1+(k+1))+1+1)) (three R t) (a+(l+b+1+j+1))
      (pay (readout R D) t u v z - h.eval (trio (readout R D) t)) := by
  have h₁ := (R.live t.1).raw_word ht.1 hD (gap_word hu hh) (by rw [Formal.eval_sub,eu,sub_self])
  have h₂ := (R.live t.2.1).raw_word ht.2.1 hD (gap_word hv hh) (by rw [Formal.eval_sub,ev,sub_self])
  have h₃ := (R.live t.2.2).raw_word ht.2.2 hD (gap_word hz hh) (by rw [Formal.eval_sub,ez,sub_self])
  have hx := (h₁.plus h₂).plus (h₃.increase (Nat.le_succ _))
  simp only [Formal.eval_sub] at hx
  simp only [trio,pay,Formal.eval_add_fun,readout,three,columns]
  convert hx using 1
  abel

#print axioms differences

end Cyclic.Orders.Joint.ScaledPair
end
