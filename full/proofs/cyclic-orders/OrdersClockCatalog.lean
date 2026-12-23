import OrdersDriftBundle
import OrdersChoiceFifth

/-! The set of recurrent letters may depend on the anchor,
and each letter may use a different support. A chart of clocks
has fixed rank even at a label with no recurrent letters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space real step)
open NearFour.Metric (Close)
open NearFour.Slope (Gap)

abbrev Written (p : ℕ) := Ends p × (Ten → ℤ)
variable {p r m n k : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)}
  {R : ℝ}

structure Catalog (U : Vec r) (W : Submodule ℝ (Vec r)) (L : ℝ)
    (m n k : ℕ) (valid : Written p → Prop) (S : Written p → ZMod p → Prop)
    (f : Written p → ZMod p → ℝ) where
  P : Written p → ZMod p →+ Space U W
  basis : Fin m → ZMod p →+ Space U W
  bounded : ∀ j, IBox n basis (P j)
  fit : ∀ j, valid j → eps k ≤ pr (S j) →
    ∀ b b', S j b → S j b' →
      Close (step U W) L (real U W (f j b-f j b')-P j (b-b'))

set_option maxHeartbeats 600000 in
theorem catalog {L : ℝ} (valid : Written p → Prop) (S : Written p → ZMod p → Prop)
    (f : Written p → ZMod p → ℝ)
    (h : ∀ {X : Type} [Nonempty X] (j : X → Written p),
      (∀ x, valid (j x)) → (∀ x, eps k ≤ pr (S (j x))) →
      ∃ (P : X → ZMod p →+ Space U W) (d : ℕ), d ≤ m ∧
        (∃ B : Fin d → (ZMod p →+ Space U W), ∀ x, IBox n B (P x)) ∧
        ∀ x b b', S (j x) b → S (j x) b' →
          Close (step U W) L (real U W (f (j x) b-f (j x) b')-P x (b-b'))) :
    Nonempty (Catalog U W L m n k valid S f) := by
  let A := fun j => valid j ∧ eps k ≤ pr (S j)
  by_cases he : Nonempty (Subtype A)
  · let _ : Nonempty (Subtype A) := he
    obtain ⟨P,d,hd,⟨B,hb⟩,hp⟩ := h (fun j : Subtype A => j.val)
      (fun j => j.property.1) (fun j => j.property.2)
    obtain ⟨B',hB'⟩ := Menu.pad B hd
    let P' := fun j => if hj : A j then P ⟨j,hj⟩ else 0
    refine ⟨⟨P',B',?_,?_⟩⟩
    · intro j
      unfold P'
      split
      · exact hB' (hb _)
      exact IBox.zero _ _
    intro j hj hs b b' hx hy
    have hv : A j := ⟨hj,hs⟩
    simp only [P',dif_pos hv]
    exact hp ⟨j,hv⟩ b b' hx hy
  exact ⟨⟨fun _ => 0,0,fun _ => IBox.zero _ _,
    fun j hj hs => (he ⟨⟨j,hj,hs⟩⟩).elim⟩⟩

theorem Catalog.agrees {L : ℝ} {valid : Written p → Prop}
    {S : Written p → ZMod p → Prop} {f : Written p → ZMod p → ℝ}
    (C : Catalog U W L m n k valid S f) (hg : Gap U W R)
    (hr : 3*((2:ℝ)^(k+1)*(L+L)) ≤ R) (hp : 2^(k+1) ≤ p)
    {x y : Written p} (hx : valid x) (hy : valid y)
    (he : eps k ≤ pr (fun b => S x b ∧ S y b))
    (hf : ∀ b, S x b → S y b → f x b = f y b) : C.P x = C.P y := by
  have ex := he.trans (Cube.pr_mono (Q:=S x) fun _ h => h.1)
  have ey := he.trans (Cube.pr_mono (Q:=S y) fun _ h => h.2)
  refine Drift.common_support hg hr he hp (fun a b => real U W (f x a-f x b))
    (C.P x) (C.P y) (fun a b ha hb => C.fit x hx ex a b ha.1 hb.1) ?_
  intro a b ha hb
  rw [hf a ha.1 ha.2,hf b hb.1 hb.2]
  exact C.fit y hy ey a b ha.2 hb.2

#print axioms catalog
#print axioms Catalog.agrees
end Cyclic.Orders.Joint.Response
end
