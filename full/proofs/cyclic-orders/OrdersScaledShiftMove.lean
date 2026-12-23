import OrdersScaledShiftAdjust

/-! The base triple is used only to compare shifts.
Equal totals and the two palette labels suffice to cancel
its joint increment up to the metric error. -/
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
variable {t t' : Trio (ZMod p)} {u v z : Formal (ZMod p)}

section
open Drop (move)
variable {S : ZMod p → Prop} {M c' : ℕ}
  (P : Selection π F S q s c' L a c N B)

def unary (E : Table π n m F) (o : ZMod p × ZMod p) (t : Trio (ZMod p)) :=
  (E.key t.1 o.1,E.key t.2.1 o.2,E.key t.2.2 (-(o.1+o.2)))

def common_shift (E : Table π n m F) (P : Selection π F S q s c' L a c N B)
    (t : Trio (ZMod p)) (o : ZMod p × ZMod p) (w : Formal (ZMod p)) :=
  Shared E P t.1 o.1 w ∧ Shared E P t.2.1 o.2 w ∧ Shared E P t.2.2 (-(o.1+o.2)) w ∧
    w.Valid (defs E t) ∧ w.Valid (defs E (move t o))

lemma same_triple {o : ZMod p × ZMod p}
    (hh : label E t = label E (move t o)) (hw : w.length ≤ 2^l)
    (ht : common_shift E P t o w) :
    Close π (2^(a+(l+(m+n+1)+1+1))) (P.D • (w.eval (trio F t) - w.eval (trio F (move t o)))) := by
  have h₁ := trio_error hw ht.2.2.2.1
  have h₂ := trio_error hw ht.2.2.2.2
  have h₃ := Rectify.sub h₁ h₂
  rw [show prototype E t = prototype E (move t o) by
    unfold prototype;rw [Drop.move_total,hh],sub_sub_sub_cancel_right,←mul_two,←pow_succ] at h₃
  rw [pow_add _ a]
  exact (h₃.nsmul P.D).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast P.hi) (by positivity))

#print axioms same_triple
end

/-! Use a single common progression to pay for all
three changes of argument, then cancel the common increments
at the frozen base. -/
section
open Drop (move)
variable {S : ZMod p → Prop} {M c' : ℕ}
  (P : Selection π F S q s c' L a c N B)

def on_rows (T : ZMod p → Prop) (t : Trio (ZMod p)) := T t.1 ∧ T t.2.1 ∧ T t.2.2

theorem change_triple {o : ZMod p × ZMod p}
    (hbase : on_rows P.T t') (hm : on_rows P.T (move t' o))
    (hh : label E t' = label E (move t' o)) (he : unary E o t = unary E o t')
    (hu : common_shift E P t' o u) (hv : common_shift E P t' o v) (hz : common_shift E P t' o z)
    (vu : u.Valid (E.tag t.1 o.1)) (vv : v.Valid (E.tag t.2.1 o.2))
    (vz : z.Valid (E.tag t.2.2 (-(o.1+o.2))))
    (hl : l+1 ≤ L) (lu : u.length ≤ 2^l) (lv : v.length ≤ 2^l) (lz : z.length ≤ 2^l)
    (ev : v.eval P.Y = u.eval P.Y) (ez : z.eval P.Y = u.eval P.Y)
    (hN : a+(l+(m+n+1)+1) ≤ M) (hT : N+1 ≤ M) :
    NearBox π (2^(M+4)) P.U (M+4) (P.D • (pay F t u v z - pay F (move t o) u v z)) := by
  obtain ⟨hk₁,hk⟩ := Prod.mk.inj he
  obtain ⟨hk₂,hk₃⟩ := Prod.mk.inj hk
  have h₁ := adjust P hbase.1 hm.1 hk₁ vu hu.1 hu.1 hl lu lu rfl hN hT
  have h₂ := adjust P hbase.2.1 hm.2.1 hk₂ vv hv.2.1 hu.2.1 hl lv lu ev hN hT
  have h₃ := adjust P hbase.2.2 hm.2.2 hk₃ vz hz.2.2.1 hu.2.2.1 hl lz lu ez hN hT
  have hleft := (h₁.sum h₂).sum (h₃.weaken (by omega : M+1 ≤ M+2) (by omega))
  have hright := same_triple P hh lu hu
  apply hleft.noise
  have ht := hright.mono (show _ ≤ (2:ℝ)^(M+3) by apply pow_le_pow_right₀ (by norm_num);omega)
  simp only [pay,move,increment,trio,Formal.eval_sub_fun,Formal.eval_add_fun,smul_sub,smul_add] at ht ⊢
  convert ht using 1
  abel

#print axioms change_triple
end

end Cyclic.Orders.Joint.ScaledPair
end
