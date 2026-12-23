import OrdersProbe
import OrdersPilot

/-! Each ordered comparison can be used with any smaller
input domain. Its conclusion persists under further thinning. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Response (Point Written Ends Ten Slots Letter Readable)
namespace Pilot
variable {p n k b : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]
open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Drift (Space)
open Cyclic.Orders.Joint.Probe (Controlled)
variable {r d m t : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {L R : ℝ}
  {D : Point (ZMod p) → Prop}

structure Task (V : Type) [AddCommGroup V] (U : Vec r) (W : Submodule ℝ (Vec r))
    (L : ℝ) (d m n : ℕ) (D : Point (ZMod p) → Prop) where
  order : Point (ZMod p) ≃ Point (ZMod p)
  valid : Written p → Prop
  q : ZMod p → ZMod p → V
  C : ZMod p → V → ℝ
  separate : Separate (Response.sndDom (D ∘ order)) q
  clocks : Family U W L d m n (D ∘ order) valid q C

def Result (A : Task V U W L d m n D) (B C H K M : ℕ) (E : Point (ZMod p) → Prop) :=
  ∃ (S : Finset (ZMod p →+ Space U W)) (j : ℕ) (Z : ZMod p → Vec j),
    Controlled S C B H M ∧ Lifts K Z ∧
    ∀ a v, A.valid v → (∑ i, v.2 i = 0) → eval (Z ∘ v.1) v.2 = 0 →
      eps n ≤ pr (Star (E ∘ A.order) a v) → (A.clocks a).P v ∈ S

omit [Module ℝ V] in
theorem Result.mono {A : Task V U W L d m n D} {B C K H M C' K' M' : ℕ}
    {E E' : Point (ZMod p) → Prop}
    (h : Result A B C H K M E) (hsub : ∀ z, E' z → E z)
    (hc : C ≤ C') (hk : K ≤ K') (hm : M ≤ M') : Result A B C' H K' M' E' := by
  obtain ⟨S,j,Z,⟨⟨T,hT,ht⟩,Y,hy⟩,hz,h⟩ := h
  obtain ⟨Y',hy'⟩ := Menu.pad Y hm
  refine ⟨S,j,Z,⟨⟨T,hT.trans (Nat.pow_le_pow_right (by decide) hc),@ht⟩,
    Y',fun x hx => hy' (hy x hx)⟩,hz.mono hk,?_⟩
  intro a v hv h0 he ha
  exact h a v hv h0 he (ha.trans (Cube.pr_mono fun _ h' i => hsub _ (h' i)))

def Fits (A : Task V U W L d m n D) (B J K t b : ℕ) :=
  Result A (B*t^b) (J*t^(2*b+1)) (8*t^b) (K*t^b) (J*t^(b+1))

omit [Module ℝ V] in
theorem Fits.mono {A : Task V U W L d m n D} {B J J' K K' t b : ℕ}
    {E E' : Point (ZMod p) → Prop} (h : Fits A B J K t b E)
    (hsub : ∀ z, E' z → E z) (hj : J ≤ J') (hk : K ≤ K') : Fits A B J' K' t b E' :=
  Result.mono h hsub (Nat.mul_le_mul_right _ hj) (Nat.mul_le_mul_right _ hk)
    (Nat.mul_le_mul_right _ hj)

#print axioms Fits.mono
end Pilot
end Cyclic.Orders.Joint
end
