import SharpShortWindowNorm

/-! The lower bound holds on every odd cycle. There is no unit-bound
assumption on the function away from the selected cubes. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Finset Coord
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [NeZero p]

theorem window_lower_map {H : Type} [AddCommGroup H] [Fintype H]
    (hp : Odd p) (α : H →+ Grid p r) (f : H → ℂ)
    (hc : ∀ (h : Fin 4 → H) (x : H),
      (∀ w : Vertex 4, ∀ i : Fin r,
        |centered (fun j => ((α (Gowers.vertex h x w) j).val:ℝ)/p) i| < 1/4) →
      Gowers.cube (fun _ : Vertex 4 => f) h x = 1) : (1/4:ℝ)^r ≤ Gowers.U 4 f := by
  refine Window.lower α f (fun h x hh => hc h x (fun w i => ?_))
  have hk : (p:ℝ)*(1/(p:ℝ)) = ↑(1:ℤ) := by
    rw [mul_one_div,div_self (by exact_mod_cast NeZero.ne p),Int.cast_one]
  have hw := Window.centered_small hp (α (Gowers.vertex h x w) i) hk
    (by rw [Int.cast_one,one_mul]; exact hh w i)
  simp only [mul_one_div] at hw
  exact hw

theorem window_lower (hp : Odd p) (a : Vec r) (ha : Coord.integral ((p : ℝ) • a)) (f : ZMod p → ℂ)
    (hc : ∀ (h : Fin 4 → ZMod p) (x : ZMod p),
      (∀ w : Vertex 4, ∀ i : Fin r, |centered (((Gowers.vertex h x w).val:ℝ) • a) i| < 1/4) →
      Gowers.cube (fun _ : Vertex 4 => f) h x = 1) :
    (1/4:ℝ)^r ≤ Gowers.U 4 f := by
  choose k hk using ha
  let α : ZMod p →+ Grid p r :=
    AddMonoidHom.mk' (fun x i => (k i : ZMod p) * x)
      (fun x y => funext fun i => mul_add _ x y)
  refine Window.lower α f (fun h x hh => hc h x (fun w i => ?_))
  exact Window.centered_small hp (Gowers.vertex h x w) (a := a i) (k := k i) (hk i) (hh w i)

theorem window_statement : WindowStatement := fun hp => window_lower hp

#print axioms window_lower_map
#print axioms window_lower
#print axioms window_statement
end Cyclic.Sharp.Obstruction
end
