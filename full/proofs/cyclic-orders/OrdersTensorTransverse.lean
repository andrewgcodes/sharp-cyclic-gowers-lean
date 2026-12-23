import OrdersTensorOriginals

/-! The two transverse slots contribute ordinary
characters with bounded integral coefficient rows. The
slot varying in the square has zero contribution. -/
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
open Refine (used shadow left right)
open Return.Anchored.Plan.Packet (point)
variable {S} {i : Fin 3}
    {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
variable {j : Fin 3} {x y : ZMod p} {u : Point (ZMod p)} {P : Opposite p r}
open Reclose (turns shear)
open NearFour.Exact (center center_circle)
open NearFour.Exact.KernelGrid (cast)
open Capacity (offsets)
variable {l : Vec (S.q+S.width) →ₗ[ℝ] ℝ} {γ : Fin S.d → ZMod p}


variable (S) in
def Sheet.square (i : Fin 3) (x y : ZMod p) (u : Point (ZMod p)) :=
  alt4 (S.mixedInput ∘ point i x y) u

lemma Sheet.square_row (S : Sheet p) (i j : Fin 3)
    (x y : ZMod p) (u : Point (ZMod p)) (k : Fin S.d) :
    S.nextRow j k (S.square i x y u) =
      alt4 ((S.slope j).lower.term j (fun t => S.X t k) ∘ point i x y) u := by
  simp only [Sheet.square,alt4,map_sub,map_add,Function.comp_apply,
    Sheet.mixedInput,Sheet.next_stack,Opposite.term]

lemma Sheet.Ordinary.vanish (h : S.Ordinary D) (hu : Quad (D ∘ point i x y) u)
    (l : Vec (S.q+S.width) →ₗ[ℝ] ℝ) :
    S.action l (S.square i x y u) i = 0 := by
  have he (k) : S.nextRow i k (S.square i x y u) = 0 := by
    rw [S.square_row,(S.slope i).lower.vary (h.visible i k) hu]
  simp only [Sheet.action,he,Pi.zero_apply,map_zero,smul_zero,sum_const_zero]

lemma Sheet.Prepared.transverse [NeZero p] (h : S.Prepared D F n r q a)
    (hu : Quad (D ∘ point i x y) u) (hne : i ≠ j) :
    ∃ z ∈ offsets (S.newWidth j) (n+2),
      cast (S.newWidth j) z = (S.slope j).lower.line i j x y u ∧
      ∀ k, S.nextRow j k (S.square i x y u) =
        S.X (entry j (point i x y 0)) k • cast (S.newWidth j) z := by
  have hh := Opposite.line_bound (h.bounded.newOK j) (h.ordinary.new_pair j) hu hne
  obtain ⟨z,hz,he⟩ := Reclose.label_of_discrepancy hh.2 hh.1
  refine ⟨z,hz,he,?_⟩
  intro k
  rw [S.square_row,(S.slope j).lower.fixed hne,he]

#print axioms Sheet.square_row
#print axioms Sheet.Ordinary.vanish
#print axioms Sheet.Prepared.transverse

end Cyclic.Orders.Joint.Response
end
