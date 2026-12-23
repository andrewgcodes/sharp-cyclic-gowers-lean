import OrdersStarCommon

/-! A single fibre of increments works for both visible sums,
both hidden sums, every private displacement, and the omitted
term. Its size is independent of the later dilation budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


variable {V J L : Type} [AddCommGroup V] [Module ℝ V] [Fintype J] [Fintype L]
  {p n k b d r s n' d' r' s' m : ℕ} [Fact (Nat.Prime p)]

def moves {S : J → ZMod p → Prop} (u : ∀ t : ZMod p, ∀ j, Walk (S j) k t)
    (w : J → ℤ) (t : ZMod p) := grid w (fun j => (u t j).coeff)

def Matches {S : J → ZMod p → Prop} (u : ∀ t : ZMod p, ∀ j, Walk (S j) k t)
    (w : J → ℤ) (q : J → ZMod p → V) (t v : ZMod p) :=
  eval (Function.uncurry q) (moves u w t) = eval (Function.uncurry q) (moves u w v)

theorem tag_fibre {S : J → ZMod p → Prop}
    (u : ∀ t : ZMod p, ∀ j, Walk (S j) k t)
    {A B : ZMod p × ZMod p → Prop} {q q' : ZMod p → ZMod p → V}
    (M : Plane p r s d n A q) (N : Plane p r' s' d' n' B q')
    (x : J → ZMod p) (c : ZMod p) (w : J → ℤ) (j₀ : J)
    (hw : cost w ≤ 2^b) (hw' : ∑ j, w j = 0)
    (ha : ∀ j, w j ≠ 0 → ∀ a, S j a → A (a,x j))
    (hb : ∀ j, w j ≠ 0 → ∀ a, S j a → B (a,c))
    (hy : eval (fun j => aug (M.Y (x j))) w = 0)
    {R : L → Type} [∀ i, Fintype (R i)] (Z : ∀ i, ZMod p → R i → ℝ)
    (hr : ∀ i, Fintype.card (R i) ≤ m) (hz : ∀ i, ∃ a, RegularLift (Z i) a)
    (hZ : ∀ i z, Bounded m (Z i z)) :
    ∃ T : ZMod p → Prop,
      eps (starPrice k n b r d (Fintype.card J) + starPrice k n' b r' d' (Fintype.card J) +
        ((k+m+1+2)*(Fintype.card J*m))*Fintype.card L) ≤ pr T ∧
      ∀ t v, T t → T v →
        Matches u w (fun j a => q a (x j)) t v ∧
        Matches u w (fun _ a => q' a c) t v ∧
        (∀ g : J → V, Matches u w (fun j _ => g j) t v) ∧
        ∀ i, Aligned u (Z i) j₀ t v := by
  have h := M.pair_price u x w j₀ hw ha hy
  have h' := N.pair_price u (fun _ => c) w j₀ hw hb
    (by rw [eval_constant,hw',zero_smul])
  obtain ⟨T,hT,H⟩ := ((h.both h').both (replicas u Z j₀ hr hz hZ)).fibre
  refine ⟨T,hT,fun t v ht hv => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := H t v ht hv
  refine ⟨h₁,h₂,fun g => ?_,h₃⟩
  have h0 (t) : eval (fun z : J × ZMod p => g z.1) (moves u w t) = 0 :=
    grid_zero (u:=fun j => (u t j).coeff) (fun j => (u t j).zero) w g
  exact (h0 t).trans (h0 v).symm

#print axioms tag_fibre
end Cyclic.Orders.Joint.Menu
end
