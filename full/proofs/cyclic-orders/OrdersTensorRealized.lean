import OrdersTensorShear

/-! Realize the transformed sheet on every retained
triple. The table remains a separate term with its original
alphabet bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (lifted combined model)
variable {S}


variable (S) in
def Sheet.radius (n : ℕ) := (2:ℝ)^(2*n) + S.width*2^(2*n)

variable (S) in
def Sheet.Realized (D : Point (ZMod p) → Prop) (F : Point (ZMod p) → ℝ)
    (n : ℕ) (G : Point (ZMod p) → Vec (S.q+S.width)) :=
  ∀ x, D x → ‖G x‖ ≤ S.radius n ∧ S.fullMap (G x) + S.table x = S.target F x ∧
    integral (G x - model S.mixedTop (S.bare x) (S.mixedInput x))

theorem Sheet.Prepared.realized [NeZero p] (h : S.Prepared D F n r q a) :
    ∃ G, S.Realized D F n G := by
  choose! v hv hv' hi using fun x hx => h.realLift.split (x:=x) hx
  refine ⟨fun x => lifted S.mixedTop (v x) (S.mixedInput x),?_⟩
  intro x hx
  have hm := h.bounded.mixed_bound x hx
  have hb : ‖v x‖ ≤ 2^(2*n) := (hv x hx).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨Reclose.lifted_bound _ hb hm,?_,Reclose.lifted_residue _ (hi x hx)⟩
  rw [Sheet.fullMap,Reclose.combined_lift]
  exact hv' x hx

lemma Sheet.Bounded.table_card [NeZero p] (h : S.Bounded D n r q a) :
    (Cube.values S.table).card ≤ 2^(n^2) :=
  (NearFour.Anchor.values_le S.table S.word (fun _ _ he => congrArg (ev S.V) he)).trans h.alphabet

#print axioms Sheet.Prepared.realized
#print axioms Sheet.Bounded.table_card

end Cyclic.Orders.Joint.Response
end
