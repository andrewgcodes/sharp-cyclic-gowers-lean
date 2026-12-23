import OrdersScaledSixDifference

/-! The reference word may be arbitrary. Only the
three input words have to respect their live private tags.
A common auxiliary word compares them to the untagged reference. -/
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


def six_cost (n m j k l a : ℕ) := a+l+(bits n j+bits n j+1)+j+k+m+n+10

theorem six (ht : Compatible R D t) (ht' : Compatible R D t') (hD : D ≤ 2^a)
    (hp : 2^(bits n j+bits n j+1) ≤ p)
    (hs : Drop.total t = Drop.total t') (hc : label E t = label E t')
    (tu : u.Valid (R.live t.1).u) (tv : v.Valid (R.live t.2.1).u) (tz : z.Valid (R.live t.2.2).u)
    (hu : u.length ≤ 2^l) (hv : v.length ≤ 2^l) (hz : z.length ≤ 2^l)
    (hw : w.length ≤ 2^l)
    (eu : u.eval id = w.eval id) (ev : v.eval id = w.eval id) (ez : z.eval id = w.eval id) :
    NearBox π (2^(six_cost n m j k l a)) (Fin.append (three R t) (three R t'))
      (six_cost n m j k l a) (D • pay F t u v z - w.eval (trio (readout R D) t')) := by
  obtain ⟨h,hh,eh,h₁,h₂⟩ := fibre R t t' hp (w.eval id)
  have hr := matched hs hc hh hD h₁ h₂
  have h₃ := differences ht hD hu hv hz hh (eu.trans eh.symm) (ev.trans eh.symm) (ez.trans eh.symm)
  have h₄ := differences ht' hD hw hw hw hh eh.symm eh.symm eh.symm
  have he : D • pay F t u v z = pay (readout R D) t u v z := by
    simp only [pay,readout,smul_add,Fit.untag _ D tu,Fit.untag _ D tv,Fit.untag _ D tz]
  rw [he]
  have hh' : pay (readout R D) t' w w w = w.eval (trio (readout R D) t') := by
    simp only [pay,trio,Formal.eval_add_fun]
  rw [hh'] at h₄
  let W := six_cost n m j k l a
  have h₅ := (h₃.pair h₄).increase (k:=W-1) (by unfold W six_cost;omega)
  have h₆ := hr.mono (show _ ≤ (2:ℝ)^(W-1) by
    apply pow_le_pow_right₀ (by norm_num);unfold W six_cost;omega)
  refine (h₅.shift (T:=2^(W-1)) ?_).mono ?_ ?_
  · convert h₆ using 1
    abel
  · change _ ≤ (2:ℝ)^W
    rw [←mul_two,←pow_succ,Nat.sub_add_cancel (by unfold W six_cost;omega)]
  · unfold six_cost
    omega

#print axioms six

end Cyclic.Orders.Joint.ScaledPair
end
