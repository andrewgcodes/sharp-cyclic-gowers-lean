import OrdersTensorSlices

/-! Project onto the actual pair domains only after
retaining a common completion for each projection. The
result holds for all maps vanishing on integral weak
directions at once. -/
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


variable (S γ U) in
def Sheet.Projected (t : ℕ) (E : Point (ZMod p) → Prop) :=
  ∀ j, ∀ {V : Type} [AddCommGroup V] (L : Vec (S.newWidth j) →+ V),
    (∀ z, integral z → z ∈ S.kernelAt γ U t j → L z = 0) →
    Separate (fun v => shadow E j v.1 v.2)
      (fun x y => L ((S.slope j).lower.H (x,y)))

theorem Sheet.Controlled.project (h : S.Controlled γ U t D)
    (hP : S.Prepared D F n r q a) {v : ℕ} (hd : eps v ≤ pr D) :
    ∃ E, (∀ x, E x → D x) ∧ eps (8*v+7) ≤ pr E ∧ S.Projected γ U t E := by
  obtain ⟨E,hE,he,hf⟩ := freiman_shadows hd
  refine ⟨E,hE,he,?_⟩
  intro j V _ L hL
  refine hf j _ (cross_slices j (L ∘ (S.slope j).lower.H) ?_)
  intro i hne x y u hu
  have hi := (Opposite.line_bound (hP.bounded.newOK j) (hP.ordinary.new_pair j) hu hne).2
  have hz := hL _ hi (h i j hne x y u hu)
  simpa only [Opposite.line,alt4,Function.comp_apply,map_sub,map_add] using hz

theorem Sheet.Projected.remainder (h : S.Projected γ U t E) (j : Fin 3)
    (R : Retraction (S.kernelAt γ U t j)) :
    Separate (fun v => shadow E j v.1 v.2) (fun x y =>
      (S.slope j).lower.H (x,y) - R.P ((S.slope j).lower.H (x,y))) := by
  let L := (LinearMap.id : Vec (S.newWidth j) →ₗ[ℝ] Vec (S.newWidth j)) - R.P
  exact h j L.toAddMonoidHom (fun z hz hw => sub_eq_zero.mpr (R.fixes z hz hw).symm)

#print axioms Sheet.Controlled.project
#print axioms Sheet.Projected.remainder

end Cyclic.Orders.Joint.Response
end
