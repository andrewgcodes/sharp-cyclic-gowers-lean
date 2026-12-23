import OrdersCornerWordCells

/-! A universal signed expression for the diagonal.
Its entire length is a function of the arity. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]


theorem present (s : ℕ) :
    ∃ w : Lines s → ℤ, diagonal (Test.atom (I:=Nodes s)) = eval (test Test.atom) w := by
  let b := Test.atom (I:=Nodes s)
  let Λ := Submodule.span ℤ (Set.range (test b))
  let L := Λ.mkQ.toAddMonoidHom
  have ht : ∀ t, test (L ∘ b) t = 0 := by
    intro t
    rw [map_test]
    exact (Submodule.Quotient.mk_eq_zero Λ).mpr
      (Submodule.subset_span (Set.mem_range_self _))
  have he : diagonal b ∈ Λ := (Submodule.Quotient.mk_eq_zero Λ).mp
    ((map_diagonal b L).symm.trans (zero _ ht))
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp he
  exact ⟨w,hw.symm⟩

def coeff (s : ℕ) := Classical.choose (present s)

def valuation (f : Nodes s → V) : (Nodes s → ℤ) →+ V :=
  AddMonoidHom.mk' (eval f) (fun a b => by
    simp only [eval,Pi.add_apply,add_smul,sum_add_distrib])

theorem expression (f : Nodes s → V) :
    diagonal f = eval (test f) (coeff s) := by
  let b := Test.atom (I:=Nodes s)
  let L := valuation f
  have hu : L ∘ b = f := funext fun x => Test.atom_eval f x
  have hh : diagonal b = eval (test b) (coeff s) := Classical.choose_spec (present s)
  have h : test f = L ∘ test b := by
    rw [← hu]
    exact funext (map_test b L)
  rw [h,show eval (L ∘ test b) (coeff s) = L (eval (test b) (coeff s))
    from Menu.eval_map L _ _,← hh,← map_diagonal,hu]

#print axioms present
#print axioms expression
end Cyclic.Orders.Joint.Corners
end
