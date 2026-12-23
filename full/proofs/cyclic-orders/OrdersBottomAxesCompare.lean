import OrdersBottomAxesApply

/-! The leading tag can be fixed on a popular family.
Subtract its one retained reference row from the other retained
rows. Only a single tag in the last slot remains, uniformly in
the evaluation input. -/
noncomputable section
namespace Cyclic.Orders.Joint.Terminal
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

section
open Ordered (slice D_succ)
variable {I : Type} {g : Row 2 (ZMod p) (I → ℝ)}

theorem collide (hg : D 2 n g) {S : ZMod p → Prop} (hs : eps k ≤ pr S) :
    ∃ (E : ZMod p → Prop) (o : ZMod p), S o ∧ eps (k+n) ≤ pr E ∧
      ∀ a, E a → S a ∧ D 1 (n+n) (slice g a - slice g o) := by
  obtain ⟨P,hP⟩ := D_succ.mp hg
  choose i hi using hP
  obtain ⟨t,ht⟩ := Return.pigeon _ i hs
  obtain ⟨o,ho,he⟩ := Cube.pr_exists ((eps_pos _).trans_le ht)
  refine ⟨_,o,ho,ht,fun a ha => ⟨ha.1,?_⟩⟩
  have h := (hi a).sub (hi o)
  rwa [ha.2,he,sub_sub_sub_cancel_right] at h

#print axioms collide
end

/-! On a common set all axis evaluations have
simultaneous integer expansions after subtracting a single row
and one suffix label. -/
section
open Ordered (slice)
variable {I : Type} {M H : ℕ} {f : Row 2 (ZMod p) (Vec r)}

theorem compare (h : Result p 2 r n d M H f)
    {S : ZMod p → Prop} (hs : eps k ≤ pr S)
    (z : I → Fin r → ℤ) (hz : ∀ x i, (z x i).natAbs ≤ 2^n) :
    ∃ (E : ZMod p → Prop) (o : ZMod p) (m : ℕ) (U : Vec m), S o ∧
      eps (k+M*n) ≤ pr E ∧ m ≤ H*(1+d+r*n^2) ∧
      ∀ a, E a → S a ∧ ∃ g : Row 1 (ZMod p) (I → ℝ),
        D 1 (M*n+M*n) g ∧ ∀ x i, IBox ((2+M)*n+1) U
          (probes z (slice f a x) i - probes z (slice f o x) i - g x i) := by
  obtain ⟨g,m,U,hg,hm,hU⟩ := h I z hz
  obtain ⟨E,o,ho,hE,hc⟩ := collide hg hs
  refine ⟨E,o,m,U,ho,hE,hm,fun a ha => ⟨(hc a ha).1,_,(hc a ha).2,?_⟩⟩
  intro x i
  have hh := (hU (Fin.cons a x) i).sub (hU (Fin.cons o x) i)
  rw [sub_sub_sub_comm] at hh
  exact hh

#print axioms compare
end

end Cyclic.Orders.Joint.Terminal
end
