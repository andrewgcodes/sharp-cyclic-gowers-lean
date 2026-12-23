import OrdersTensorScreen

/-! The discrepancy rows in the actual transverse
slots lie in the selected spaces whenever the two fixed
labels are outside the common exception. -/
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


lemma table_difference (S : Sheet p) (i : Fin 3) (x y : ZMod p) (u : Point (ZMod p)) :
    alt4 (S.table ∘ point i x y) u ∈ Reclose.diffs (Cube.values S.table) :=
  Reclose.diffs_mem (Cube.value_mem _ _) (Cube.value_mem _ _)
    (Cube.value_mem _ _) (Cube.value_mem _ _)

variable (S γ U α) in
def Sheet.Obstruction (t : ℕ) :=
  Reclose.blocked S.newWidth (S.generators γ) U α t (Cube.values S.table)

set_option maxHeartbeats 2300000 in
theorem Sheet.Prepared.both (h : S.Prepared D F n r q a) (hγ : S.Characters γ)
    (ht : ∀ l ∈ U, Tube S.fullMap (eps (B+4)) l) (hs : S.Screens U α D)
    (hu : Quad (D ∘ point i x y) u)
    (hg : ¬S.Obstruction γ U α (n+2) i (x,y)) :
    (S.slope (left i)).lower.line i (left i) x y u ∈ S.kernelAt γ U (n+2) (left i) ∧
    (S.slope (right i)).lower.line i (right i) x y u ∈ S.kernelAt γ U (n+2) (right i) := by
  obtain ⟨z,hz,w,hw,he,he',hp⟩ := h.square_turns hu hγ
  rw [← he,← he']
  refine Reclose.force_both U (Reclose.slot S.newWidth (S.generators γ) (left i))
    (Reclose.slot S.newWidth (S.generators γ) (right i))
    (S.kernelAt γ U (n+2) (left i)) (S.kernelAt γ U (n+2) (right i))
    α (v:=(x,y)) (Z:=Cube.values S.table) hg hz hw (table_difference S i x y u) ?_
  intro l hl
  have hi := (ht l hl).1
  have h₀ := move_turns (hp l hi) (hs l hl i x y u hu)
  rwa [Sheet.frequency_slot γ hi,Sheet.frequency_slot γ hi] at h₀

#print axioms table_difference
#print axioms Sheet.Prepared.both

end Cyclic.Orders.Joint.Response
end
