import OrdersArrayLiftDepth

/-! The mixed terms consume weight from both inputs.
In particular, multiplication agrees with addition in the
quotient by the sum of the two input levels. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {l : ℕ} {f g : Sample m → ℝ}


def Filtered (w : Fin d → ℕ) (i : ℕ) (X : Sample m → Vec d) :=
  ∀ a, Depth i (w a) (fun y => X y a)

variable {X Y : Sample m → Vec d}

lemma Filtered.drop (h : Filtered w i X) (hle : j ≤ i) : Filtered w j X :=
  fun a => (h a).weaken hle le_rfl

lemma filtered_one (hw : ∀ a, 1 ≤ w a) (h : Family w X) : Filtered w 1 X := by
  intro a
  obtain ⟨P,hp,he⟩ := h a
  exact ⟨P,Or.inr (by have := hw a; omega),he⟩

lemma cross_depth {F : Vec d → Vec d → ℝ} (h : Cross w k F)
    (hx : Filtered w i X) (hy : Filtered w j Y) :
    Depth (i+j) k (fun z => F (X z) (Y z)) := by
  induction h with
  | zero => exact Depth.zero _ _
  | pair a b => exact (hx a).mul (hy b)
  | left a _ ih =>
    simpa only [zero_add] using ((hx a).weaken (Nat.zero_le i) le_rfl).mul ih
  | right a _ ih =>
    simpa only [zero_add] using ((hy a).weaken (Nat.zero_le j) le_rfl).mul ih
  | scale q _ ih => exact ih.scale _
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.weaken le_rfl h

theorem mixed_layer (G : Model d) (hx : Filtered G.w i X) (hy : Filtered G.w j Y) :
    Filtered G.w (i+j) (fun z => G.mul (X z) (Y z) - (X z + Y z)) :=
  fun a => cross_depth (G.law a) hx hy

theorem filtered_mul (G : Model d) (hx : Filtered G.w i X) (hy : Filtered G.w i Y) :
    Filtered G.w i (fun z => G.mul (X z) (Y z)) := by
  intro a
  have h := (cross_depth (G.law a) hx hy).weaken (Nat.le_add_right i i) le_rfl
  simpa only [sub_add_cancel] using h.add ((hx a).add (hy a))

theorem filtered_inv (G : Model d) (hx : Filtered G.w i X) :
    Filtered G.w i (fun z => G.inv (X z)) := by
  suffices ∀ n, Filtered G.w i (fun z => G.solve (X z) n) from this G.step
  intro n
  induction n with
  | zero => exact fun _ => Depth.zero _ _
  | succ n ih => exact fun a => (ih a).sub (filtered_mul G hx ih a)

#print axioms Filtered.drop
#print axioms filtered_one
#print axioms cross_depth
#print axioms mixed_layer
#print axioms filtered_mul
#print axioms filtered_inv

end Cyclic.Orders.Joint.ArrayLift
end
