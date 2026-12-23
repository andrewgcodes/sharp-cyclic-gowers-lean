import OrdersTripletKeysPayment

/-! Measure the frozen stack after a fixed prefix
subtraction. Both the number of measured digits and the number
of tags are chosen before the word length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Tests (Ask Value)
open Menu (eval cost)
variable {f : ZMod p → Grid p} {a z : ZMod p} {t u : ℕ}
open Drop (Trio total)
open Tests (First Second Match Good)
variable {A C g : ℕ}
open Digits (Tuple Measured)
open Walks (Palette)

section
variable (F : Board n e W f) (R : Private s r f)
    (D : First j g n 0 W R.V F.key (fun _ => True))

omit [NeZero p] in
lemma regular {h : Grid p} (hh : chain (boxBalls e W) 2 n h) (x z : ZMod p) :
    Palette (n+n) (boxBalls e W) (star x z h) := by
  have ht := (Coefficients.chain_bounds (H:=ZMod p) (boxBalls e W) 1).sub
    ((Coefficients.chain_succ.mp hh).1 x) ((Coefficients.chain_succ.mp hh).1 z)
  exact Walks.from_chain (F:=slice h x - slice h z) ht

structure Witness (x z : ZMod p) (b : ℕ) where
  q : ℕ
  dim : ℕ
  Z : ZMod p → Fin dim → ℤ
  tag : ZMod p → Idx b
  pos : 1 ≤ q
  small : q ≤ 2^b
  tuple : Tuple b Z
  read : ∀ w : Formal (ZMod p), w.Valid tag → w.eval Z = 0 →
    ∀ l, w.length ≤ 2^l → ∀ i, IBox (l+1+b) W (q • w.eval (star x z (f (D.a i)))) ∧
      IBox (l+1+b) W (q • w.eval (star x z (F.P (D.c i))))

theorem measure (j : ℕ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ {p n d e : ℕ} [NeZero p], 2 ≤ n → e ≤ n →
      p ≤ 2^(n^2+1) → d ≤ 2^(48*n) →
      ∀ {s r g : ℕ} {W : Vec d} {f : ZMod p → Grid p}
        (F : Board n e W f) (R : Private s r f)
        (D : First (j+1) g n 0 W R.V F.key (fun _ => True)) (x z : ZMod p),
      Nonempty (Witness F R D x z (J*n)) := by
  obtain ⟨C,hC,h⟩ := Digits.simultaneous
  let J := (j+1)*C
  have hJ : 1 ≤ J := Nat.mul_pos (by omega) hC
  refine ⟨J+J+(J+J),by omega,?_⟩
  intro p n d e _ hn he hp hd s r g W f F R D x z
  have h₀ : n ≤ n+n := Nat.le_add_right _ _
  have h₁ : p ≤ 2^((n+n)^2+1) := hp.trans (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.pow_le_pow_left h₀ 2) _))
  have h₂ := hd.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 48 h₀))
  have ha := h (hn.trans h₀) (he.trans h₀) h₁ h₂ (F:=fun i => star x z (f (D.a i)))
    (fun i => regular (F.row _) _ _)
  have hb := h (hn.trans h₀) (he.trans h₀) h₁ h₂ (F:=fun i => star x z (F.P (D.c i)))
    (fun i => regular (F.reg _) _ _)
  obtain ⟨q,r,Z,t,hq,hb,hZ,hT⟩ := ha.join hb
  rw [show (J+J+(J+J))*n = (j+1)*C*(n+n)+(j+1)*C*(n+n) by unfold J;ring]
  exact ⟨⟨q,r,Z,t,hq,hb,hZ,fun w hv hw l hl i =>
    ⟨hT w hv hw l hl (Sum.inl i),hT w hv hw l hl (Sum.inr i)⟩⟩⟩

#print axioms measure
end

/-! At a fixed prefix, equality of measurements in two
roles is sufficient for agreement of the original stack. -/
section
variable (F : Board n e W f) (R : Private s r f)
    (D : First j g n 0 W R.V F.key (fun _ => True))

variable {F R D} {x : ZMod p} (M : Witness F R D x z b)
    {i j' : Formal (ZMod p)}

lemma Witness.short (hi : i.length ≤ 2^l) :
    (M.q • i).length ≤ 2^(l+b) := by
  rw [Formal.length_nsmul]
  apply (Nat.mul_le_mul M.small hi).trans
  rw [← pow_add,add_comm]

lemma once (g : Grid p) (q : ℕ) (i : Formal (ZMod p)) :
    observe z (fun _ : Fin 1 => x) (fun _ => q • i) g = q • i.eval (star x z g) := by
  simp only [observe,Fintype.sum_unique,Formal.eval_nsmul]

theorem Witness.match_two (hi : i.Valid M.tag) (hj : j'.Valid M.tag)
    (wi : i.length ≤ 2^l) (wj : j'.length ≤ 2^l)
    (he : i.eval (Meet.lift M.Z) = j'.eval (Meet.lift M.Z)) (hl : l+2+b ≤ k) :
    Match D k
      (sample F z (fun _ : Fin 1 => x) (fun _ => M.q • i) -
       sample F z (fun _ : Fin 1 => x) (fun _ => M.q • j')) := by
  have ht : (i-j').length ≤ 2^(l+1) := by
    rw [pow_succ,mul_two]
    exact (Formal.length_sub i j').trans (Nat.add_le_add wi wj)
  have hz : (i-j').eval M.Z = 0 := by rw [Formal.eval_sub,Meet.equal he,sub_self]
  intro a
  have hv := M.read _ (hi.sub hj) hz (l+1) ht a
  simp only [Tests.row,Tests.proto,sample,Pi.sub_apply,Sum.elim_inl,Sum.elim_inr,once]
  rw [Formal.eval_sub,Formal.eval_sub,smul_sub,smul_sub] at hv
  exact ⟨hv.1.mono hl,hv.2.mono hl⟩

#print axioms Witness.short
#print axioms Witness.match_two
end

end Cyclic.Orders.Joint.Triplet
end
