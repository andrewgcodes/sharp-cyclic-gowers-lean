import OrdersScaledSixAbsolute

/-! At a common scale there is a fixed one-bit
allowance for a sum, a difference or an extra error. -/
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
variable {d : ℕ} {x y : G} {P : Fin d → G}

lemma NearBox.weaken (h : NearBox π (2^m) P n x) (hm : m ≤ k) (hn : n ≤ k) :
    NearBox π (2^k) P k x :=
  h.mono (pow_le_pow_right₀ (by norm_num) hm) hn

lemma NearBox.diff (hx : NearBox π (2^m) P m x) (hy : NearBox π (2^m) P m y) :
    NearBox π (2^(m+1)) P (m+1) (x-y) := by
  rw [pow_succ,mul_two]
  exact hx.sub hy

lemma NearBox.sum (hx : NearBox π (2^m) P m x) (hy : NearBox π (2^m) P m y) :
    NearBox π (2^(m+1)) P (m+1) (x+y) := by
  rw [← sub_neg_eq_add x]
  exact hx.diff hy.neg

lemma NearBox.noise (hx : NearBox π (2^m) P m x) (hy : Close π (2^m) (y-x)) :
    NearBox π (2^(m+1)) P (m+1) y := by
  rw [pow_succ,mul_two]
  exact (hx.shift hy).mono le_rfl (by omega)

lemma NearBox.split {c : ℕ} {Q : Fin c → G} (hx : NearBox π (2^m) P m x)
    (hy : NearBox π (2^m) Q m y) :
    ∃ z w, IBox (m+1) P z ∧ IBox (m+1) Q w ∧ Close π (2^(m+1)) (x+y-(z+w)) := by
  obtain ⟨z,hz,h₁⟩ := hx
  obtain ⟨w,hw,h₂⟩ := hy
  rw [pow_succ,mul_two]
  exact ⟨_,_,hz.mono (by omega),hw.mono (by omega),by rw [add_sub_add_comm];exact h₁.add h₂⟩

#print axioms NearBox.noise
#print axioms NearBox.split
end

/-! Changing the argument in a fixed row difference
uses the first test twice. Matching the defect tags then
changes the live row at the cost of a lifted error. -/
section
def increment (F : ZMod p → ZMod p → G) (x h : ZMod p) := F x - F (x+h)

lemma increment_close {x y h : ZMod p} (he : E.key x h = E.key y h)
    (ht : w.Valid (E.tag x h)) (ht' : w.Valid (E.tag y h)) (hw : w.length ≤ 2^l) :
    Close π (2^(l+(m+n+1)+1)) (w.eval (increment F x h) - w.eval (increment F y h)) := by
  have h₁ := E.pay x h hw ht
  have h₂ := E.pay y h hw ht'
  rw [he] at h₁
  rw [pow_succ,mul_two,increment,increment,Formal.eval_sub_fun,Formal.eval_sub_fun]
  convert Rectify.sub h₁ h₂ using 1
  abel

variable {S : ZMod p → Prop} {M c' : ℕ}
  (P : Selection π F S q s c' L a c N B)

def Shared (E : Table π n m F) (P : Selection π F S q s c' L a c N B)
    (x h : ZMod p) (w : Formal (ZMod p)) :=
  w.Valid (P.colors x) ∧ w.Valid (P.colors (x+h)) ∧ w.Valid (E.tag x h)

lemma adjust {x y h : ZMod p}
    (hy : P.T y) (hy' : P.T (y+h)) (he : E.key x h = E.key y h)
    (hv : w.Valid (E.tag x h)) (hw : Shared E P y h w) (hz : Shared E P y h z)
    (hl : l+1 ≤ L) (hw' : w.length ≤ 2^l) (hz' : z.length ≤ 2^l)
    (he' : w.eval P.Y = z.eval P.Y)
    (hN : a+(l+(m+n+1)+1) ≤ M) (hT : N+1 ≤ M) :
    NearBox π (2^(M+1)) P.U (M+1) (P.D • (w.eval (increment F x h) - z.eval (increment F y h))) := by
  have hh : (w-z).length ≤ 2^L := by
    apply (w.length_sub z).trans
    apply (Nat.add_le_add hw' hz').trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hl
  have h₀ : (w-z).eval P.Y = 0 := by rw [Formal.eval_sub,he',sub_self]
  have h₁ := P.test _ hy _ hh (hw.1.sub hz.1) h₀
  have h₂ := P.test _ hy' _ hh (hw.2.1.sub hz.2.1) h₀
  have hu := ((h₁.diff h₂).weaken hT hT)
  have hc := (increment_close he hv hw.2.2 hw').nsmul P.D
  apply hu.noise
  have hq : (P.D:ℝ) ≤ 2^a := by exact_mod_cast P.hi
  have hd : (P.D:ℝ)*2^(l+(m+n+1)+1) ≤ 2^M := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num) hN)
    rw [pow_add _ a]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  simp only [increment,Formal.eval_sub,Formal.eval_sub_fun,smul_sub] at hc ⊢
  convert hc.mono hd using 1
  abel

#print axioms increment_close
#print axioms adjust
end

end Cyclic.Orders.Joint.ScaledPair
end
