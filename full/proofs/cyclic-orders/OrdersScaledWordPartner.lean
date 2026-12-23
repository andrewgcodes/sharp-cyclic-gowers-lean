import OrdersScaledClockStack
import OrdersRectNearFourBoxes

/-! Changing a common denominator acts on both the
integer coefficients and the metric error. Its bit length
is the only cost in each bound. -/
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
variable {φ : ZMod p → G} {w : Formal (ZMod p)}
    {x y : G} {P : Fin d → G} {R T : ℝ} {q D : ℕ}

section
lemma NearBox.mono (h : NearBox π R P n x) (hr : R ≤ T) (hn : n ≤ m) :
    NearBox π T P m x := by
  obtain ⟨z,hz,hc⟩ := h
  exact ⟨z,hz.mono hn,hc.mono hr⟩

lemma NearBox.neg (h : NearBox π R P n x) : NearBox π R P n (-x) := by
  obtain ⟨z,hz,hc⟩ := h
  refine ⟨-z,?_,by rw [show -x - -z = -(x-z) by abel];exact hc.neg⟩
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨-v,by simpa using hv,by simp [ev]⟩

lemma NearBox.sub (hx : NearBox π R P n x) (hy : NearBox π T P n y) :
    NearBox π (R+T) P (n+1) (x-y) := by
  obtain ⟨a,ha,h₁⟩ := hx
  obtain ⟨b,hb,h₂⟩ := hy
  exact ⟨a-b,ha.sub hb,by rw [sub_sub_sub_comm];exact Rectify.sub h₁ h₂⟩

lemma scale_box (h : IBox n P x) (hq : q ≤ 2^k) : IBox (k+n) P (q • x) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨q • w,fun i => ?_,?_⟩
  · rw [Pi.smul_apply,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul hq (hw i)
  rw [he,ev,ev,smul_sum]
  exact sum_congr rfl (fun i _ => by rw [Pi.smul_apply,smul_assoc])

lemma NearBox.mul (h : NearBox π R P n x) (hq : q ≤ 2^k) :
    NearBox π (q*R) P (k+n) (q • x) := by
  obtain ⟨z,hz,hc⟩ := h
  exact ⟨_,scale_box hz hq,by rw [← smul_sub];exact hc.nsmul q⟩

lemma NearBox.shift (h : NearBox π R P n x) (he : Close π T (y-x)) :
    NearBox π (T+R) P n y := by
  obtain ⟨z,hz,hc⟩ := h
  exact ⟨z,hz,by simpa using he.add hc⟩

lemma multiple {E : Type} [NormedAddCommGroup E] {ρ : E →+ G}
    (h : Close ρ (2^m) (q • x)) (hq : 1 ≤ q) (hd : q ∣ D) (hD : D ≤ 2^n) :
    Close ρ (2^(n+m)) (D • x) := by
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm,mul_smul,pow_add]
  have hc : c ≤ 2^n := (Nat.le_mul_of_pos_left _ hq).trans hD
  exact (h.nsmul c).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

#print axioms NearBox.mul
#print axioms multiple
end

/-! For a fixed chart the real linear readout vanishes
on a zero word. The tag disappears on its own fibres, leaving
only the polynomial metric error. -/
section
variable [Fact (Nat.Prime p)]

lemma eval_mul (D : ℕ) (w : Formal (ZMod p)) (φ : ZMod p → G) :
    w.eval (D • φ) = D • w.eval φ :=
  Formal.eval_map w (AddMonoidHom.mk' (fun x : G => D • x) (fun a b => smul_add _ a b)) φ

theorem Fit.kill (g : Fit π cover φ n m)
    (hw : w.length ≤ 2^l) (ht : w.Valid g.u) (he : w.eval g.Y = 0) :
    Close π (2^(l+(m+1))) (g.q • w.eval φ) := by
  let f := fun x => cover (g.L (g.Y x))
  let t := g.T ∘ g.u
  have h₀ (x) : Close π (2^m) ((g.q • φ - f - t) x) := g.ok x
  have ht' : w.eval t = 0 := ht.eval_eq_zero _ (fun _ _ e => congrArg g.T e)
  have hf : w.eval f = 0 := by
    unfold f
    have hL : w.eval (fun x => g.L (g.Y x)) = g.L (w.eval g.Y) :=
      Formal.eval_map w g.L.toAddMonoidHom g.Y
    rw [Formal.eval_map,hL,he,map_zero,map_zero]
  have hh := word_error h₀ hw
  rw [Formal.eval_sub_fun,ht',sub_zero,Formal.eval_sub_fun,hf,sub_zero,eval_mul] at hh
  exact hh

#print axioms Fit.kill
end

/-! A live chart still pays only for its private columns
after multiplying by any prebudgeted multiple of its
denominator. -/
section
variable [Fact (Nat.Prime p)]

theorem Fit.partner (g : Fit π cover φ n m)
    (hw : w.length ≤ 2^l) (ht : w.Valid g.u) (he : w.eval id = 0)
    (hd : g.q ∣ D) (hD : D ≤ 2^k) :
    NearBox π (2^(k+(l+(m+1)))) g.box (k+(l+n+1)) (D • w.eval φ) := by
  obtain ⟨c,rfl⟩ := hd
  have hc : c ≤ 2^k := (Nat.le_mul_of_pos_left _ g.lo).trans hD
  rw [mul_comm,mul_smul,pow_add]
  exact ((g.word hw ht he).mul hc).mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) le_rfl

#print axioms Fit.partner
end

end Cyclic.Orders.Joint.ScaledPair
end
