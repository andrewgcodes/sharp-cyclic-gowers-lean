import OrdersTripletFiberValue

/-! Stack the tuple coordinates before evaluating
the input. Only one pair of defect labels is required, regardless
of the number of coordinates. -/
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
open Cyclic.Orders.Joint.Mixed (Leaf)
open Walks (Palette)
open Menu (eval)
open NearFour.Slope (alt4)
open Cyclic.Orders.Joint.Guide (Pay)
variable {φ ψ : ZMod p → ZMod p → ℝ}

section
lemma sum_eval (z : Fin r → ℤ) (w : Fin m → ℤ) (x : Vec r) (y : Vec m) :
    eval (Fin.append x y) (Fin.append z w) = eval x z + eval y w := by
  unfold eval
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

omit [NeZero p] in
lemma join {f : ZMod p → Vec r} {g : ZMod p → Vec m}
    (hf : Palette n (boxes r e W) f) (hg : Palette j (boxes m e W) g) :
    Palette (n+j) (boxes (r+m) e W) (fun x => Fin.append (f x) (g x)) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  have hσ : Fintype.card (Idx n × Idx j) = 2^(n+j) := by simp only [Idx,Fintype.card_prod,
    Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hσ
  refine ⟨fun i => Fin.append (P (σ.symm i).1) (Q (σ.symm i).2),?_⟩
  intro x y
  obtain ⟨a,ha⟩ := hP x y
  obtain ⟨b,hb⟩ := hQ x y
  refine ⟨σ (a,b),?_⟩
  simp only [Equiv.symm_apply_apply]
  intro i
  cases i using Fin.addCases with
  | left i =>
    simpa only [Pi.sub_apply,Pi.add_apply,Fin.append_left] using!
      ((boxes r e W).mono (Nat.le_add_right n j) ha) i
  | right i =>
    simpa only [Pi.sub_apply,Pi.add_apply,Fin.append_right] using!
      ((boxes m e W).mono (Nat.le_add_left j n) hb) i

omit [NeZero p] in
lemma negative {f : ZMod p → Vec r} (hf : Palette n (boxes r e W) f) :
    Palette n (boxes r e W) (-f) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨-P,?_⟩
  intro x y
  obtain ⟨a,ha⟩ := hP x y
  refine ⟨a,?_⟩
  convert (boxes r e W).inv ha using 1
  simp only [Pi.neg_apply]
  abel

#print axioms join
#print axioms negative
end

/-! The class of suffix palettes with measured
horizontal coefficients is closed under the bounded signed row
combinations used in the extension. -/
section
def RowOK (W : Vec d) (e n : ℕ) (φ : ZMod p → ZMod p → ℝ) := Nonempty (Leaf n e W φ)

lemma zero (n e : ℕ) (W : Vec d) : RowOK W e n (0 : ZMod p → ZMod p → ℝ) := by
  refine ⟨⟨0,fun _ => 0,fun _ => 0,⟨Nat.zero_le _,fun _ i => Fin.elim0 i,?_⟩,?_,?_⟩⟩
  · unfold NearFour.Regular
    apply (card_le_univ _).trans
    simpa using (show 1 ≤ 2^n from Nat.one_le_two_pow)
  · exact ⟨0,fun _ _ => ⟨⟨0,by positivity⟩,fun i => Fin.elim0 i⟩⟩
  intro x y
  simp [eval]

lemma plus (hφ : RowOK W e n φ) (hψ : RowOK W e j ψ) : RowOK W e (n+j) (φ+ψ) := by
  obtain ⟨A⟩ := hφ
  obtain ⟨B⟩ := hψ
  refine ⟨⟨_,_,_,A.tuple.append B.tuple,join A.row B.row,?_⟩⟩
  intro x y
  rw [Pi.add_apply,Pi.add_apply,A.formula,B.formula,sum_eval]

lemma opposite (hφ : RowOK W e n φ) : RowOK W e n (-φ) := by
  obtain ⟨A⟩ := hφ
  refine ⟨⟨A.r,A.z,-A.C,A.tuple,negative A.row,?_⟩⟩
  intro x y
  simp only [Pi.neg_apply,A.formula,eval,smul_neg,sum_neg_distrib]

theorem row_bounds (e : ℕ) (W : Vec d) :
    Ordered.Bounds (RowOK (p:=p) W e) where
  zero n := zero n e W
  mono := by
    rintro a b x ⟨Q⟩ h
    exact ⟨⟨Q.r,Q.z,Q.C,Q.tuple.mono h,Batch.palette Q.row h,Q.formula⟩⟩
  add := plus
  sub := by
    intro a b x y h₁ h₂
    rw [sub_eq_add_neg]
    exact plus h₁ (opposite h₂)

#print axioms row_bounds
end

end Cyclic.Orders.Joint.Triplet
end
