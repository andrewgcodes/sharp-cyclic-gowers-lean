import OrdersPilotEqual

/-! Fit the two frozen families on a projected axis. Every
recurrent word annihilating this additional list is then
eligible at each partner with exactly the same measured value. -/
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
open Cyclic.Orders.Joint.Drift (Space real step)

variable {r d m : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {L R : ℝ}
  {D E : Point (ZMod p) → Prop} {u : Pattern (ZMod p) k}

abbrev Family (U : Vec r) (W : Submodule ℝ (Vec r)) (L : ℝ) (d m n : ℕ)
    (D : Point (ZMod p) → Prop) (valid : Written p → Prop)
    (q : ZMod p → ZMod p → V) (C : ZMod p → V → ℝ) :=
  ∀ a : ZMod p, Response.Catalog U W L d m n valid (Star D a)
    (fun j b => C b (Measure q a j))

omit [Module ℝ V] in
theorem same_clock {valid : Written p → Prop} {q : ZMod p → ZMod p → V}
    {C : ZMod p → V → ℝ} (X : Family U W L d m n D valid q C)
    (hg : Gap U W R) (hr : 3*((2:ℝ)^(n+1)*(L+L)) ≤ R) (hp : 2^(n+1) ≤ p)
    (hq : Separate (Response.sndDom D) q)
    (hs : ∀ z, E z → Incidence D u z) (a : ZMod p) (j : Written p)
    (hj : valid j) (ha : eps n ≤ pr (Star E a j))
    (hw : eval (anchor u q ∘ j.1) j.2 = 0) (i : Fin k) :
    (X a).P j = (X (partner a u i)).P j := by
  have h₁ (b) (h : Star E a j b) : Star D a j b := fun t =>
    (hs _ (h t)).1
  have h₂ (b) (h : Star E a j b) : Star D (partner a u i) j b := fun t =>
    ((hs _ (h t)).2 i).1
  obtain ⟨b,hb⟩ := Cube.pr_exists ((eps_pos _).trans_le ha)
  have he := same_input hq hs hb hw i
  refine Drift.common_support hg hr ha hp
    (fun b c => real U W (C b (Measure q a j) - C c (Measure q a j)))
    _ _ (fun b c hu hv => (X a).fit j hj (ha.trans (Cube.pr_mono h₁)) b c (h₁ _ hu) (h₁ _ hv))
    ?_
  intro b c hu hv
  rw [he]
  exact (X _).fit j hj (ha.trans (Cube.pr_mono h₂)) b c (h₂ _ hu) (h₂ _ hv)

#print axioms same_clock
end Pilot
end Cyclic.Orders.Joint
end
