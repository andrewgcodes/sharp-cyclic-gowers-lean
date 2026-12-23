import OrdersResponsePairs
import OrdersDenomExactFourThin

/-! Keep the residual as a genuine separately Freiman function on
the same pairs. Only colors of the two visible arrays are frozen. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open NearFour (Vec Lifts BiAffine)
open Cube (pr)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p n m r s d : ℕ}

def Chart (n m : ℕ) (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → V) : Prop :=
  ∃ (r s d : ℕ) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (U : Fin d → V) (P : Form r s V) (Q : Fin d → BiAffine r s)
    (I : ZMod p → ZMod p → V), Lifts n Z ∧ Lifts n Y ∧ d ≤ m ∧
    Separate D I ∧ (∀ a x, D (a,x) → q a x = P.eval (Z a) (Y x) + I a x) ∧
    ∀ a x, D (a,x) → ∃ e : Vec d, (∀ j, |e j| ≤ (2:ℝ)^n) ∧
      (∀ j, ∃ z : ℤ, e j - (Q j).eval (Z a) (Y x) = z) ∧ I a x = ∑ j, e j • U j

theorem Chart.restrict {D S : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
    (h : Chart n m D q) (hs : ∀ z, S z → D z) : Chart n m S q := by
  obtain ⟨r,s,d,Z,Y,U,P,Q,I,hZ,hY,hd,hI,he,hv⟩ := h
  refine ⟨r,s,d,Z,Y,U,P,Q,I,hZ,hY,hd,⟨?_,?_⟩,fun a x h => he _ _ (hs _ h),
    fun a x h => hv _ _ (hs _ h)⟩
  · exact fun i a b c e ha hb hc he' => hI.1 i a b c e (hs _ ha) (hs _ hb) (hs _ hc) (hs _ he')
  exact fun i a b c e ha hb hc he' => hI.2 i a b c e (hs _ ha) (hs _ hb) (hs _ hc) (hs _ he')

lemma left_sum (P : Form r s V) (x y z t : Vec r) (u : Vec s) (h : x+y=z+t) :
    P.eval x u + P.eval y u = P.eval z u + P.eval t u := by
  have he := congrArg P.left h
  have hb := congrArg (fun w => P.bil w u) h
  simp only [map_add,LinearMap.add_apply] at he hb
  unfold Form.eval
  rw [← sub_eq_zero]
  have h₁ := sub_eq_zero.mpr he
  have h₂ := sub_eq_zero.mpr hb
  apply Eq.trans _ ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))
  abel

lemma right_sum (P : Form r s V) (x y z t : Vec s) (u : Vec r) (h : x+y=z+t) :
    P.eval u x + P.eval u y = P.eval u z + P.eval u t := by
  have he := congrArg P.right h
  have hb := congrArg (P.bil u) h
  simp only [map_add] at he hb
  unfold Form.eval
  rw [← sub_eq_zero]
  have h₁ := sub_eq_zero.mpr he
  have h₂ := sub_eq_zero.mpr hb
  apply Eq.trans _ ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))
  abel

theorem chart [NeZero p] {D : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {U : Fin d → V}
    {P : Form r s V} {Q : Fin d → BiAffine r s} (hZ : Lifts n Z) (hY : Lifts n Y)
    (hd : d ≤ m) (hq : Separate D q) (he : eps n ≤ pr D) (hv : Represents n D q Z Y U P Q) :
    ∃ S, (∀ z, S z → D z) ∧ eps (5*n+8) ≤ pr S ∧ Chart n m S q := by
  obtain ⟨c,hc⟩ := NearFour.Exact.freiman_color hZ
  obtain ⟨d',hd'⟩ := NearFour.Exact.freiman_color hY
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j:=2*n+4) (fun z => c z.1) he
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j:=2*n+4) (fun z => d' z.2) hi
  let S := fun z : ZMod p × ZMod p => d' z.2 = j ∧ c z.1 = i ∧ D z
  let I := fun a x => q a x - P.eval (Z a) (Y x)
  refine ⟨S,fun z hz => hz.2.2,by rw [show 5*n+8=n+(2*n+4)+(2*n+4) by omega]; exact hj,r,s,d,Z,Y,U,P,Q,I,hZ,hY,hd,
    ⟨?_,?_⟩,?_,?_⟩
  · intro u a b c₁ t ha hb h₁ ht h
    unfold I
    rw [sub_add_sub_comm,sub_add_sub_comm (q u c₁),hq.1 u _ _ _ _ ha.2.2 hb.2.2 h₁.2.2 ht.2.2 h,
      right_sum _ _ _ _ _ _ (hd' j _ _ _ _ ha.1 hb.1 h₁.1 ht.1 h)]
  · intro u a b c₁ t ha hb h₁ ht h
    unfold I
    rw [sub_add_sub_comm,sub_add_sub_comm (q c₁ u),hq.2 u _ _ _ _ ha.2.2 hb.2.2 h₁.2.2 ht.2.2 h,
      left_sum _ _ _ _ _ _ (hc i _ _ _ _ ha.2.1 hb.2.1 h₁.2.1 ht.2.1 h)]
  · intro a x _
    unfold I; abel
  intro a x hx
  obtain ⟨e,hb,hh,he'⟩ := hv a x hx.2.2
  exact ⟨e,hb,hh,by unfold I;rw [he',add_sub_cancel_left]⟩

end Cyclic.Orders.Joint.Response
end
