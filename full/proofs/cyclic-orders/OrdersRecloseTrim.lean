import OrdersRecloseBoth

/-! Exclude all exceptional fixed pairs in one cut.
A subsequent common-completion selection retains every
already valid projection. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Gowers
open NearFour.Exact (center center_circle center_unique chi_center_le)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {D : ZMod p → Prop} {S : Finset (ZMod p)}
open NearFour (Vec)
open NearFour.Exact.KernelGrid (cast)
open Capacity (offsets offsets_card in_offsets)
open Coord (integral)
variable {V : Type} [AddCommGroup V] {X : Type} {j r s m : ℕ} {Z : Finset V}
open Denom.Exact (ev)
variable (U : Set X) (f : X → Fin r → ZMod p) (g : X → Fin s → ZMod p)
    (W : Submodule ℝ (Vec r)) (W' : Submodule ℝ (Vec s)) (α : X → V → ℝ)


open Response (Point)
open Response.TripleSlope (companion turn)

lemma companion_pr (P : ZMod p × ZMod p → Prop) (i : Fin 3) :
    pr (fun t => P (companion i t)) = pr P := by
  rw [← Cube.pr_equiv (turn i)]
  simp only [companion,Equiv.symm_apply_apply]
  exact Moments.pr_second P (ZMod p)

theorem trim {D : Point (ZMod p) → Prop} (hD : eps n ≤ pr D)
    (P : Fin 3 → ZMod p × ZMod p → Prop)
    (hP : ∀ i, pr (P i) ≤ eps (n+3)) :
    ∃ E, (∀ x, E x → D x) ∧ eps (n+1) ≤ pr E ∧
      ∀ x, E x → ∀ i, ¬P i (companion i x) := by
  let Q := fun x => ∀ i, ¬P i (companion i x)
  have hh (i) : pr (fun x => P i (companion i x)) ≤ eps (n+3) :=
    (companion_pr (P i) i).le.trans (hP i)
  have hb : pr (fun x => ¬Q x) ≤ Counting.size (Fin 3)*eps (n+3) := by
    apply le_trans _ (Cube.pr_union_bound hh)
    refine Cube.pr_mono ?_
    intro x hx
    exact not_forall_not.mp hx
  refine ⟨fun x => D x ∧ Q x,fun _ h => h.1,le_trans ?_ (Cube.pr_replace hD hb),fun _ h => h.2⟩
  rw [Counting.size,Fintype.card_fin,Ordered.eps_add',Ordered.eps_add']
  norm_num [eps]
  linarith only [show 0 ≤ ((2:ℝ)^n)⁻¹ by positivity]

#print axioms companion_pr
#print axioms trim

end Cyclic.Orders.Joint.Reclose
end
