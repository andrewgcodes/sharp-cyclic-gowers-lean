import OrdersApexEmbedProduct
import OrdersPartnersQuantProduct

/-! A tower of iterated dilations is a filtered product homomorphism.
The factor with exponent zero detects the lattice, and every factor
projection is contractive for the quotient chain metric. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Interleaved
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

namespace Tower

def stage (π : G.Hom J) (D : J.Hom J) (j : ℕ) : G.Hom J where
  toFun x := (D.toFun^[j]) (π.toFun x)
  mul x y := by
    induction j with
    | zero => exact π.mul x y
    | succ j ih => simp only [Function.iterate_succ_apply',ih,D.mul]
  level n x hx := by
    induction j with
    | zero => exact π.level n x hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact D.level n _ ih
  lattice x hx := by
    induction j with
    | zero => exact π.lattice x hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact D.lattice _ ih

abbrev product (J : Model e) (n : ℕ) :=
  Interleaved.model (d := fun _ : Fin (n+1) => e) (fun _ => J)

def hom (π : G.Hom J) (D : J.Hom J) (n : ℕ) : G.Hom (product J n) where
  toFun x := pack (d := fun _ : Fin (n+1) => e) (fun _ => J)
    (fun i => (stage π D i.val).toFun x)
  mul x y := by
    apply ext_read
    intro i
    rw [read_mul,read_pack,read_pack,read_pack,(stage π D i.val).mul]
  level k x hx := by
    refine all_keys (d := fun _ : Fin (n+1) => e) (fun _ => J) ?_
    intro i j hj
    rw [pack_key]
    exact (stage π D i.val).level k x hx j (by simpa only [product,model,weight_key] using hj)
  lattice x hx := by
    apply (integral_iff (d := fun _ : Fin (n+1) => e) (fun _ => J) _).mpr
    intro i
    rw [read_pack]
    exact (stage π D i.val).lattice x hx

variable (π : G.Hom J) (D : J.Hom J) (n : ℕ)

theorem project (x : Vec d) (i : Fin (n+1)) :
    read (d := fun _ : Fin (n+1) => e) (fun _ => J) ((hom π D n).toFun x) i =
      (D.toFun^[i.val]) (π.toFun x) := by
  rw [hom,read_pack]
  rfl

theorem lattice (hi : ∀ x, integral (π.toFun x) ↔ integral x) (x : Vec d) :
    integral ((hom π D n).toFun x) ↔ integral x := by
  refine ⟨fun h => (hi x).mp ?_,(hom π D n).lattice x⟩
  have hz := (integral_iff (d := fun _ : Fin (n+1) => e) (fun _ => J) _).mp h 0
  rw [project] at hz
  exact hz

theorem contraction (x y : Vec d) (j : ℕ) (hj : j ≤ n) :
    J.dist ((D.toFun^[j]) (π.toFun x)) ((D.toFun^[j]) (π.toFun y)) ≤
      (product J n).dist ((hom π D n).toFun x) ((hom π D n).toFun y) := by
  have h := Interleaved.distance (d := fun _ : Fin (n+1) => e) (fun _ => J)
    ((hom π D n).toFun x) ((hom π D n).toFun y) ⟨j,Nat.lt_succ_of_le hj⟩
  rw [project,project] at h
  exact h

theorem realized (hJ : J.Realized) : (product J n).Realized := by
  have hr : J.Rationality 1 := (J.rationality_iff 1).mpr hJ.lie_height
  have hp : J.PresentationHeight 1 := (J.presentation_iff 1).mpr (by simpa using hJ.group_height)
  have hh := Interleaved.unit_heights (d := fun _ : Fin (n+1) => e)
    (fun _ => J) (fun _ => hr) (fun _ => hp)
  exact (product J n).realized hh.1 hh.2

end Tower

theorem tower (hJ : J.Realized) (π : G.Hom J)
    (hi : ∀ x, integral (π.toFun x) ↔ integral x) (D : J.Hom J) (n : ℕ) :
    ∃ (u : ℕ) (U : Model u), u = (n+1)*e ∧ U.step = J.step ∧ U.Realized ∧
      ∃ ψ : G.Hom U, (∀ x, integral (ψ.toFun x) ↔ integral x) ∧
        ∀ x y, ∀ j : ℕ, j ≤ n →
          J.dist ((D.toFun^[j]) (π.toFun x)) ((D.toFun^[j]) (π.toFun y)) ≤
            U.dist (ψ.toFun x) (ψ.toFun y) := by
  refine ⟨_,Tower.product J n,?_,?_,Tower.realized n hJ,Tower.hom π D n,
    Tower.lattice π D n hi,Tower.contraction π D n⟩
  · simp [Interleaved.dim_eq]
  · exact step_const (d := fun _ : Fin (n+1) => e) (fun _ => J) (fun _ => rfl)

#print axioms Tower.contraction
#print axioms tower
end Cyclic.Orders.Nil
end
