import OrdersRecloseExceptions

/-! Reverse the roles of the fixed labels without
changing the observation set. The two discrepancy conclusions
then hold for the very same four corners. -/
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


def eitherBad (n : ℕ) (Z : Finset V) (v : ZMod p × ZMod p) :=
  exception n Z U f g W α v ∨ exception n Z U g f W' α v.swap

theorem either_mass (hz : Z.card ≤ 2^j)
    (h : ∀ z ∈ offsets r n, cast r z ∉ W →
      2^(labelCost r s n j+(m+1)+2) ≤ (residues U f z).card)
    (h' : ∀ z ∈ offsets s n, cast s z ∉ W' →
      2^(labelCost s r n j+(m+1)+2) ≤ (residues U g z).card) :
    pr (eitherBad U f g W W' α n Z) ≤ eps m := by
  have h₁ := exceptional_mass hz U f g W α h
  have h₂ := exceptional_mass hz U g f W' α h'
  rw [← Cube.pr_equiv (Equiv.prodComm _ _) (exception n Z U g f W' α)] at h₂
  unfold eitherBad
  refine (Cube.union_bound _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [Ordered.eps_add',show eps 1=1/2 by norm_num [eps]]
  linarith

omit [NeZero p] in
theorem force_both {v : ZMod p × ZMod p}
    (h : ¬eitherBad U f g W W' α n Z v)
    {z : Fin r → ℤ} {z' : Fin s → ℤ} {w : V}
    (hz : z ∈ offsets r n) (hz' : z' ∈ offsets s n) (hw : w ∈ diffs Z)
    (ha : ∀ x ∈ U, ∃ m : ℤ,
      |center (ev (f x) z * v.1) + center (ev (g x) z' * v.2) + α x w - m| ≤ 1/64) :
    cast r z ∈ W ∧ cast s z' ∈ W' := by
  refine ⟨outside_exception U f g W α (not_or.mp h).1 hz hz' hw ha,
    outside_exception U g f W' α (not_or.mp h).2 hz' hz hw ?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := ha x hx
  exact ⟨m,by rw [add_comm (center _) (center _)] at hm;exact hm⟩

#print axioms either_mass
#print axioms force_both

end Cyclic.Orders.Joint.Reclose
end
