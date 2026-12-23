import OrdersReclosePower
import OrdersJointFive

/-! Select a graph at every arity. The parameter d
counts the label directions after the first, so the starting
norm has order d+3. The real representative is fixed before
any of the line restrictions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n b p : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}


structure Selected (d n : ℕ) {p : ℕ} [NeZero p] (f : ZMod p → ℝ)
    (E : X p (d+1) → Prop) (ξ : X p (d+1) → ZMod p) : Prop where
  popular : eps n ≤ Cube.pr E
  lines : ∀ i, Spectrum.Lines E ξ i
  heavy : ∀ a, E a → eps n ≤ freqMass f a (ξ a)

theorem select (d : ℕ) (hn : 1 ≤ n) (hf : unit f)
    (hu : eps n ≤ Gowers.U (d+3) (fun x => (f x:ℂ))) :
    ∃ E ξ, Selected d (Spectrum.cost d*n) f E ξ := by
  obtain ⟨E,ξ,he,hl,hm⟩ := Spectrum.select d hf hn hu
  exact ⟨E,ξ,he,hl,hm⟩

theorem selected_two {D : X p 3 → Prop} {ν : X p 3 → ZMod p} :
    Selected 2 n f D ν ↔ Triple n f D ν :=
  ⟨fun h => ⟨h.popular,h.lines,h.heavy⟩,fun h => ⟨h.popular,h.lines,h.heavy⟩⟩

#print axioms select
#print axioms selected_two

end Cyclic.Orders.Joint.Arity
end
