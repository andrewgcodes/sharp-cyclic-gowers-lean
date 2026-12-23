import OrdersGowersFlagDefs

/-! The forward choice of conjugations commutes with forming the
four-factor test, at every order including odd orders. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ}

lemma corner_fourth (F : Word r → ZMod p → ℂ) (a b t : ZMod p) (h : X p r) (x : ZMod p) :
    corner (fun w => fourthFn (F w) a b t) h x = fourthFn (corner F h) a b t x := by
  have hs (u v : ZMod p) (w : Word r) : vertex h u w + v = vertex h (u+v) w := by
    unfold vertex
    abel
  simp only [corner,fourthFn,hs,twist_mul,twist_conj,prod_mul_distrib,← map_prod]

lemma der_fourth (f : ZMod p → ℂ) (a b t : ZMod p) (h : X p r) (x : ZMod p) :
    der (fourthFn f a b t) h x = fourthFn (der f h) a b t x :=
  corner_fourth (fun _ => f) a b t h x

theorem fourth [NeZero p] (f : ZMod p → ℂ) (h : X p r) (t : ZMod p) :
    (𝔼 a, 𝔼 b, avg (fourthFn f a b t) h) =
      ∑ ξ, (↑(‖hat (der f h) ξ‖^4) : ℂ) * chi ξ t := by
  simp only [avg,der_fourth,fourth_raw]

theorem der_bound {f : ZMod p → ℂ} (hf : Bdd f) (h : X p r) : Bdd (der f h) := by
  intro x
  rw [der,corner,norm_prod]
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro w _
  rw [norm_twist]
  exact hf _

#print axioms corner_fourth
#print axioms fourth
end Cyclic.Orders.Flag
end
