import OrdersRecloseGood

/-! One real coordinate for each mixed product,
using the actual varying block widths. Neither the dictionary
nor the ordinary triaffine term is copied into this list. -/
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


abbrev Sheet.Positions :=
  (Σ i, Fin (1+S.d+S.d) × Fin (S.oldWidth i)) ⊕ (Σ i, Fin S.d × Fin (S.newWidth i))

def Sheet.width := Fintype.card S.Positions

def Sheet.stack (u : ∀ i, Fin (1+S.d+S.d) → Vec (S.oldWidth i))
    (v : ∀ i, Fin S.d → Vec (S.newWidth i)) : Vec S.width := fun j =>
  match (Fintype.equivFin S.Positions).symm j with
  | .inl ⟨i,x,y⟩ => u i x y
  | .inr ⟨i,x,y⟩ => v i x y

def Sheet.prev : Vec S.width →ₗ[ℝ] (∀ i, Fin (1+S.d+S.d) → Vec (S.oldWidth i)) :=
  LinearMap.pi fun i => LinearMap.pi fun x => LinearMap.pi fun y =>
    LinearMap.proj (Fintype.equivFin S.Positions (.inl ⟨i,x,y⟩))

def Sheet.nextRow (i : Fin 3) (x : Fin S.d) : Vec S.width →ₗ[ℝ] Vec (S.newWidth i) :=
  LinearMap.pi fun y => LinearMap.proj (Fintype.equivFin S.Positions (.inr ⟨i,x,y⟩))

lemma Sheet.prev_stack (u v) : S.prev (S.stack u v) = u := by
  funext i x y
  change S.stack u v (Fintype.equivFin S.Positions (.inl ⟨i,x,y⟩)) = _
  simp [Sheet.stack]

lemma Sheet.next_stack (u v) (i x) : S.nextRow i x (S.stack u v) = v i x := by
  funext y
  change S.stack u v (Fintype.equivFin S.Positions (.inr ⟨i,x,y⟩)) = _
  simp [Sheet.stack]

lemma Sheet.extended {u v : Vec S.width} (ho : S.prev u = S.prev v)
    (hn : ∀ i x, S.nextRow i x u = S.nextRow i x v) : u = v := by
  funext j
  obtain ⟨k,rfl⟩ := (Fintype.equivFin S.Positions).surjective j
  rcases k with ⟨i,x,y⟩ | ⟨i,x,y⟩
  · exact congrFun (congrFun (congrFun ho i) x) y
  exact congrFun (hn i x) y

#print axioms Sheet.prev_stack
#print axioms Sheet.next_stack
#print axioms Sheet.extended

end Cyclic.Orders.Joint.Response
end
