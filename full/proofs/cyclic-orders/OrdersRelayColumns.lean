import OrdersReturnTwoFinal
import OrdersResponseScalar

/-! Use one copy of the old scalar list in each
component. The temporary list is used only to encode and decode
a joint measurement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Relay
open Finset
open Denom.Exact (IBox ev)
open NearFour (Vec Regular)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Three (Small)
open Menu (eval)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n b d e r l m k t : ℕ} [NeZero m] {W : Vec d}


abbrev Sides (r d : ℕ) := Fin r × Fin d

def columns (r : ℕ) (W : Vec d) (u : Sides r d) : Vec r := Pi.single u.1 (W u.2)

def data (r : ℕ) (W : Vec d) := columns r W ∘ (Fintype.equivFin _).symm

lemma entries (W : Vec d) (z : Sides r d → ℤ) (i : Fin r) :
    (eval (columns r W) z) i = ev W (fun j => z (i,j)) := by
  simp only [eval,Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,columns,Pi.single_apply]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [ev]
  intro j _ hj
  simp [Ne.symm hj]

lemma encode (x : Vec r) (h : (boxes r e W).near t x) :
    (boxBalls e (data r W)).near t x := by
  have h₀ (i : Fin r) : ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ t * 2^e) ∧ x i = ev W z := h i
  choose z hz he using h₀
  let f := fun u : Sides r d => z u.1 u.2
  let σ := (Fintype.equivFin (Sides r d)).symm
  refine ⟨f ∘ σ,fun i => hz _ _,?_⟩
  have hh : x = eval (columns r W) f := by
    funext i
    rw [entries]
    exact he i
  exact hh.trans (σ.sum_comp (fun u => f u • columns r W u)).symm

#print axioms encode
end Cyclic.Orders.Joint.Relay
end
