import OrdersScaledWordPartner

/-! The palette defect only needs its tag to agree
at the endpoints of each edge of the word. The error then
costs its radius times twice the word length. -/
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
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D : ℕ} {w : Formal (ZMod p)}

section
def Table.tag (E : Table π n m F) (x y : ZMod p) := (E.defect x y).choose

lemma Table.pay (E : Table π n m F) (x y : ZMod p)
    (hw : w.length ≤ 2^l) (ht : w.Valid (E.tag x y)) :
    Close π (2^(l+(m+n+1))) (w.eval (F x) + w.eval (F y) - w.eval (F (x+y)) -
      w.eval (E.P (E.key x y))) := by
  obtain ⟨T,hT⟩ := (E.defect x y).choose_spec
  let t := T ∘ E.tag x y
  have hg (z) : Close π (2^(m+n))
      ((F x + F y - F (x+y) - E.P (E.key x y) - t) z) := hT z
  have hz : w.eval t = 0 := ht.eval_eq_zero _ (fun _ _ e => congrArg T e)
  have hh := word_error hg hw
  rw [Formal.eval_sub_fun,hz,sub_zero,Formal.eval_sub_fun,Formal.eval_sub_fun,
    Formal.eval_add_fun] at hh
  exact hh

lemma add_three {X Y A B : G} {s : ℕ} (hx : Close π (2^s) (X+Y-A-B))
    (ha : Close π (2^s) A) (hb : Close π (2^s) B) :
    Close π (2^(s+2)) (X+Y) := by
  have hh := (hx.add hb).add ha
  rw [sub_add_cancel,sub_add_cancel] at hh
  exact hh.mono (by rw [pow_add];linarith [show 0 ≤ (2:ℝ)^s by positivity])

#print axioms Table.pay
end

/-! After clearing the denominators of the fixed sum
and the prototype, a live word lies in the negative of its
partner's private box up to lifted error. -/
section
theorem Charts.compare (R : Charts π cover E j k) (x y : ZMod p)
    (hk : m+n ≤ k) (hj : j ≤ k) (hw : w.length ≤ 2^l)
    (hh : w.eval id = 0)
    (hp : w.Valid (R.live y).u) (ht : w.Valid (E.tag x y))
    (hs : w.Valid (R.live (x+y)).u) (hc : w.Valid (R.proto (E.key x y)).u)
    (h₁ : w.eval (R.live (x+y)).Y = 0) (h₂ : w.eval (R.proto (E.key x y)).Y = 0)
    (hD : D ≤ 2^a) (hy : (R.live y).q ∣ D) (hd : (R.live (x+y)).q ∣ D)
    (hd' : (R.proto (E.key x y)).q ∣ D) :
    NearBox π (2^(a+l+k+4)) (R.live y).box (a+l+k+4) (D • w.eval (F x)) := by
  let s := a+(l+(k+1))
  have hE := (E.pay x y hw ht).nsmul D
  rw [smul_sub,smul_sub,smul_add] at hE
  have hL : (D:ℝ)*2^(l+(m+n+1)) ≤ 2^s := by
    unfold s
    rw [pow_add 2 a]
    exact mul_le_mul (by exact_mod_cast hD) (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity) (by positivity)
  have hS := multiple ((R.live (x+y)).kill hw hs h₁) (R.live _).lo hd hD
  have hP := multiple ((R.proto (E.key x y)).kill hw hc h₂) (R.proto _).lo hd' hD
  have hclose := add_three (hE.mono hL) hS hP
  have hY := ((R.live y).partner hw hp hh hy hD).neg
  rw [← sub_neg_eq_add (D • w.eval (F x))] at hclose
  refine (hY.shift hclose).mono ?_ (by omega)
  change (2:ℝ)^(s+2)+2^s ≤ _
  rw [show a+l+k+4 = s+3 by unfold s;omega,pow_add (2:ℝ) s 2,pow_add (2:ℝ) s 3]
  linarith [show 0 ≤ (2:ℝ)^s by positivity]

#print axioms Charts.compare
end

end Cyclic.Orders.Joint.ScaledPair
end
