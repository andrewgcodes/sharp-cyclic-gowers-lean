import OrdersMixedProjectRanks

/-! Combine two rectangle estimates by taking
products of the corresponding labels. The lengths add and no
generator is duplicated within either list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Restore
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open NearFour.PairProof
open NearFour.Three (Small)
variable {B : AxisFamily n Y} {s t : Slot p j}
open Cyclic.Orders.Joint.Guide (cross Named Pay)
open Cyclic.Orders.Joint.Mixed (scale Family)
variable {a o k₁ k₂ : ℕ} {f : ZMod p → ZMod p → ZMod p → ℝ}
  {φ ψ : ZMod p → ZMod p → ℝ}

section
omit [NeZero p] in
lemma cross_sub (x x' y z : ZMod p) :
    cross (φ-ψ) x x' y z = cross φ x x' y z - cross ψ x x' y z := by
  simp only [cross,Pi.sub_apply]
  abel

omit [NeZero p] in
lemma separate {V : Vec r} (hφ : Pay j k b V φ) (hψ : Pay j k b V ψ) :
    Pay (j+j) (k+k) (b+1) V (φ-ψ) := by
  obtain ⟨u,hu⟩ := hφ
  obtain ⟨v,hv⟩ := hψ
  have hc : Fintype.card (Idx j × Idx j) = 2^(j+j) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hc
  obtain ⟨t,ht⟩ := hu.pair hv
  refine ⟨fun x => σ (u x,v x),t,?_⟩
  intro y z he x x' h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (σ.injective h)
  rw [cross_sub]
  exact ((ht y z he).1 x x' h₁).sub ((ht y z he).2 x x' h₂)

omit [NeZero p] in
lemma combine (hφ : Pay j k b W φ) (hψ : Pay k₁ k₂ l U ψ) :
    Pay (j+k₁) (k+k₂) (max b l) (Fin.append W U) (φ+ψ) := by
  obtain ⟨u,hu⟩ := hφ
  obtain ⟨v,hv⟩ := hψ
  have hc : Fintype.card (Idx j × Idx k₁) = 2^(j+k₁) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hc
  obtain ⟨t,ht⟩ := hu.pair hv
  refine ⟨fun x => σ (u x,v x),t,?_⟩
  intro y z he x x' h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (σ.injective h)
  have h₃ := (((ht y z he).1 x x' h₁).mono (le_max_left b l)).append
    (((ht y z he).2 x x' h₂).mono (le_max_right b l))
  convert h₃ using 1
  simp only [cross,Pi.add_apply]
  abel

omit [NeZero p] in
lemma unscale {q : ℕ} (hq : 1 ≤ q) (h : Pay j k b U (q • φ)) :
    Pay j k b (Batch.divide q U) φ := by
  obtain ⟨u,v,hv⟩ := h
  refine ⟨u,v,?_⟩
  intro y z he x x' hx
  apply Batch.quotient hq
  simpa only [cross,smul_sub,Pi.smul_apply] using hv y z he x x' hx

#print axioms separate
#print axioms combine
#print axioms unscale
end

/-! The old additive defects have a small rectangle
discrepancy on their own labels. Subtraction against the two
retained rows cancels their common reference. -/
section
variable (F : Family n e W f)

def original (a b : ZMod p) := f a + f b - f (a+b) - F.P (F.key a b)

lemma original_paid (a b : ZMod p) : Pay n n (n+e+2) W (original F a b) := by
  refine ⟨F.left a b,F.right a b,?_⟩
  intro y z he x x' hx
  have h₁ := (F.defect a b x y).sub (F.defect a b x z)
  have h₂ := (F.defect a b x' y).sub (F.defect a b x' z)
  rw [he,sub_sub_sub_cancel_right,hx] at h₁
  rw [he,sub_sub_sub_cancel_right] at h₂
  have h := h₁.sub h₂
  convert h using 1
  simp only [cross,original,Pi.sub_apply,Pi.add_apply]
  abel

def term (v : ZMod p) (i j : Idx n) := f v + F.P i - F.P j

theorem recover {x v y z o : ZMod p} (he : x+z=v+y)
    (hy : Pay j k b U (f y - f o)) (hz : Pay j k b U (f z - f o)) :
    Pay (n+n+(j+j)) (n+n+(k+k)) (max (n+e+2+1) (b+1)) (Fin.append W U)
      (f x - term F v (F.key x z) (F.key v y)) := by
  have h₁ := separate (original_paid F x z) (original_paid F v y)
  have h₂ := separate hy hz
  have h := combine h₁ h₂
  convert h using 1
  unfold original term
  rw [he]
  abel

#print axioms original_paid
#print axioms recover
end

/-! Every mixed row differs from one member of a
short table by an input label, a suffix label, and one common
scalar progression. The number of first labels is fixed by the
density and the original prototype count. -/
section
def Restored (n j k b : ℕ) (U : Vec m) (f : ZMod p → ZMod p → ZMod p → ℝ) :=
  ∃ P : Idx n → ZMod p → ZMod p → ℝ, ∀ x, ∃ i, Pay j k b U (f x - P i)

theorem total (F : Family n e W f) {S : ZMod p → Prop} {q : ℕ} {o : ZMod p}
    (hq : 1 ≤ q) (hS : eps a ≤ pr S)
    (h : ∀ x, S x → Pay j k b U (Cyclic.Orders.Joint.Mixed.scale q f x - Cyclic.Orders.Joint.Mixed.scale q f o)) :
    Restored (a+1+(n+n)) (n+n+(j+j)) (n+n+(k+k)) (max (n+e+2+1) (b+1))
      (Fin.append W (Batch.divide q U)) f := by
  have hh (x) (hx : S x) : Pay j k b (Batch.divide q U) (f x - f o) := by
    apply unscale hq
    rw [smul_sub]
    exact h x hx
  obtain ⟨v,_,_,hv⟩ := Ordered.tag_cover hS
  have hc : Fintype.card (Idx (a+1) × Idx n × Idx n) = 2^(a+1+(n+n)) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hc
  refine ⟨(fun t : Idx (a+1) × Idx n × Idx n => term F (v t.1) t.2.1 t.2.2) ∘ σ.symm,?_⟩
  intro x
  obtain ⟨i,y,z,hy,hz,he,_⟩ := hv x
  refine ⟨σ (i,F.key x z,F.key (v i) y),?_⟩
  rw [Function.comp_apply,σ.symm_apply_apply]
  exact recover F he (hh y hy) (hh z hz)

#print axioms total
end

/-! Return explicit functions on the two label sets.
This separates the two unrestricted terms from the bounded
error with no change of rank or precision. -/
section
omit [NeZero p] in
lemma unpack (h : Pay j k b U φ) :
    ∃ (x : ZMod p → Idx j) (y : ZMod p → Idx k)
      (P : Idx j → ZMod p → ℝ) (Q : ZMod p → Idx k → ℝ),
      ∀ a c, IBox b U (φ a c - P (x a) c - Q a (y c)) := by
  obtain ⟨x,y,h⟩ := h
  let u := Function.invFun x
  let v := Function.invFun y
  refine ⟨x,y,fun k c => φ (u k) c,fun a k => φ a (v k) - φ (u (x a)) (v k),?_⟩
  intro a c
  have ht := h c (v (y c)) (Function.invFun_eq (f:=y) (Set.mem_range_self c)).symm a
    (u (x a)) (Function.invFun_eq (f:=x) (Set.mem_range_self a)).symm
  unfold cross at ht
  rwa [sub_sub_sub_comm] at ht

#print axioms unpack
end

end Cyclic.Orders.Joint.Restore
end
