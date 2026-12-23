import OrdersTensorTrim

/-! Convert vanishing transverse squares into
exact real identities on each fixed completion. This is
done before taking the pair projection. -/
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
open Reclose (Tube Retraction Wide killed enlarged insertTop)
variable {S} [Fact (Nat.Prime p)] {N b m B t : ℕ}
    {γ : Fin S.d → ZMod p} {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)}
    {ω : Fin m → Vec (S.q+S.width)}
open Refine (used shadow left right)
open Return.Anchored.Plan.Packet (point)
open Reclose (turns shear slot)
open NearFour.Exact (center)
open NearFour.Exact.KernelGrid (cast)
open Capacity (offsets)
variable {i j : Fin 3} {x y : ZMod p} {u : Point (ZMod p)}
    {E : Point (ZMod p) → Prop}
    {α : (Vec (S.q+S.width) →ₗ[ℝ] ℝ) → ℝ → ℝ}
variable {V : Type} [AddCommGroup V]


lemma freiman_of_zero {T : ZMod p → Prop} {f : ZMod p → V}
    (h : ∀ u, Quad T u → alt4 f u = 0) : Freiman T f := by
  intro x y z w hx hy hz hw he
  have ht : x+y-z=w := by rw [he];abel
  have hh := h (x,y,z) ⟨hx,hy,hz,ht.symm ▸ hw⟩
  change f x + f y - f z - f (x+y-z) = 0 at hh
  rw [ht,sub_eq_zero,sub_eq_iff_eq_add,add_comm (f w)] at hh
  exact hh

set_option maxHeartbeats 1600000 in
lemma cross_slices (j : Fin 3) (g : ZMod p × ZMod p → V)
    (h : ∀ i, i ≠ j → ∀ a b u, Quad (D ∘ point i a b) u →
      alt4 (g ∘ companion j ∘ point i a b) u = 0) (z : ZMod p) :
    Separate (fun t => D (point j t.1 t.2 z)) (fun x y => g (x,y)) := by
  have hh (i : Fin 3) (hi : i ≠ j) (a b : ZMod p) :=
    freiman_of_zero (h i hi a b)
  fin_cases j
  · exact ⟨fun x => hh 2 (by decide) z x,fun y => hh 1 (by decide) z y⟩
  · exact ⟨fun x => hh 2 (by decide) x z,fun y => hh 0 (by decide) z y⟩
  exact ⟨fun x => hh 1 (by decide) x z,fun y => hh 0 (by decide) y z⟩

#print axioms freiman_of_zero
#print axioms cross_slices

end Cyclic.Orders.Joint.Response
end
