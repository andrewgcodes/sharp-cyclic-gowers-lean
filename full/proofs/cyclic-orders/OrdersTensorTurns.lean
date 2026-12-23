import OrdersTensorTransverse

/-! Compute the entire four-point test modulo one
by the two ordinary characters. The coefficient rows depend
only on the square, before the dual functional is fixed. -/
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


lemma sum_except {A : Type} [AddCommGroup A] (v : Fin 3 → A) (i : Fin 3)
    (h : v i = 0) : ∑ j, v j = v (left i) + v (right i) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change v 0 = 0 at h
    change _ = v 1 + v 2
    rw [h,zero_add]
  · change v 1 = 0 at h
    change _ = v 0 + v 2
    rw [h,add_zero]
  change v 2 = 0 at h
  change _ = v 0 + v 1
  rw [h,add_zero]

set_option maxHeartbeats 1600000 in
theorem Sheet.Prepared.square_turns [NeZero p] (h : S.Prepared D F n r q a)
    (hu : Quad (D ∘ point i x y) u) (hγ : S.Characters γ) :
    ∃ z ∈ offsets (S.newWidth (left i)) (n+2),
    ∃ w ∈ offsets (S.newWidth (right i)) (n+2),
      cast (S.newWidth (left i)) z = (S.slope (left i)).lower.line i (left i) x y u ∧
      cast (S.newWidth (right i)) w = (S.slope (right i)).lower.line i (right i) x y u ∧
      ∀ l : Vec (S.q+S.width) →ₗ[ℝ] ℝ, (∀ v, integral v → ∃ a : ℤ, l v = a) →
        turns ((l.comp (shear S.mixedTop)) (S.square i x y u)) =
          turns (center (ev (S.frequency l γ (left i)) z * x) +
            center (ev (S.frequency l γ (right i)) w * y)) := by
  obtain ⟨z,hz,he,h₁⟩ := h.transverse hu (other_first i)
  obtain ⟨w,hw,he',h₂⟩ := h.transverse hu (other_second i)
  simp only [slot_first] at h₁
  simp only [slot_second] at h₂
  refine ⟨z,hz,w,hw,he,he',?_⟩
  intro l hl
  rw [S.turn_sum l hl (S.square i x y u) (h.old_integral hu),
    sum_except (S.action l (S.square i x y u)) i (h.ordinary.vanish hu l),
    S.action_eval l γ hγ _ _ x z h₁,S.action_eval l γ hγ _ _ y w h₂,map_add]
  exact congrArg₂ (· + ·) (center_circle _).symm (center_circle _).symm

#print axioms sum_except
#print axioms Sheet.Prepared.square_turns

end Cyclic.Orders.Joint.Response
end
