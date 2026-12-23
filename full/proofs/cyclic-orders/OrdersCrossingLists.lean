import OrdersCrossingExchange

/-! A list of bounded tests with coefficients that omit
the first direction. Taking two rows exposes precisely
the representation needed for the common spectral estimate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


structure TestList (p k : ℕ) (I : Type) [Fintype I] where
  table : X p k → I → ZMod p → ℂ
  coeff : X p k → I → ℂ
  unit : ∀ w i, Bdd (table w i)
  mass : ∀ w, budget (coeff w)

def TestList.test (L : TestList p r I) (v : X p (r+1)) :=
  combine (L.table (Fin.tail v)) (L.coeff (Fin.tail v)) (v 0)

omit [Fact (Nat.Prime p)] in
lemma TestList.bounded (L : TestList p r I) : Bdd L.test :=
  fun v => combine_bdd (L.unit (Fin.tail v)) (L.mass (Fin.tail v)) (v 0)

def TestList.slices (L : TestList p (r+1) I) (h : X p r) (i : I) (x y : ZMod p) :=
  L.table (Fin.cons y h) i x

def TestList.privateAt (L : TestList p (r+1) I) (h : X p r) (y : ZMod p) :=
  L.coeff (Fin.cons y h)

omit [Fact (Nat.Prime p)] in
lemma TestList.slices_unit (L : TestList p (r+1) I) (h : X p r) (i : I) (x : ZMod p) :
    Bdd (L.slices h i x) := fun y => L.unit (Fin.cons y h) i x

omit [Fact (Nat.Prime p)] in
lemma TestList.slices_mass (L : TestList p (r+1) I) (h : X p r) (y : ZMod p) :
    budget (L.privateAt h y) := L.mass (Fin.cons y h)

omit [Fact (Nat.Prime p)] in
lemma TestList.slices_eq (L : TestList p (r+1) I) (h : X p r) :
    twoRows L.test h = blend (L.slices h) (L.privateAt h) := by
  funext x y
  simp only [twoRows,TestList.test,Fin.tail_cons,Fin.cons_zero,blend,combine,
    TestList.slices,TestList.privateAt]

#print axioms TestList.bounded
#print axioms TestList.slices_unit
#print axioms TestList.slices_mass
#print axioms TestList.slices_eq

end Cyclic.Orders.Joint.Crossing
end
