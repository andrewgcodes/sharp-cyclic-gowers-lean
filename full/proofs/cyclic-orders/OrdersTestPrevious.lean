import OrdersTestPeak

/-! Include all previous witnesses and all padding labels in
one sampling law. Its two halves are treated separately. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Cube (pr)
variable [Nonempty W] [NeZero n]

theorem previous {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hd : 1 ≤ d)
    (hd' : 64*n ≤ (d:ℝ)*δ^2)
    (A : I → Z m) (f : I → ℂ) (hf : ∀ i, ‖f i‖ = 1)
    (o : I) (ha : A o = 0) (ho : f o = 1) (z : W → I) (a : Fin n → I)
    (hi : Function.Injective (A ∘ z))
    (he : Aligned (position (n:=d*(J+2)) (A ∘ z) (A ∘ attach o (mixed z a)))
      (weight (f ∘ z) (f ∘ attach o (mixed z a))))
    (hs : (univ.image (position (n:=d*(J+2)) (A ∘ z) (A ∘ attach o (mixed z a)))).card ≤
      2^J * Fintype.card W) :
    ∃ (M : ℕ) (_ : NeZero M) (v : Grid M m),
      (∀ j, ‖f (a j) * phase (A (a j)) v-1‖ ≤ δ) ∧
      4*(n:ℝ)*pr (fun j => δ < ‖f (z j)*phase (A (z j)) v-1‖) ≤ 1 := by
  obtain ⟨M,hM,v,hv⟩ := peak _ _ _ _ _ hi (fun w => hf (z w)) he hs
  have h := sharp hd A f hf o ha ho (mixed z a) v hv
  let P := fun i => δ < ‖f i*phase (A i) v-1‖
  have hx : 8*(n:ℝ)*pr (fun s => P (mixed z a s)) ≤ 1 := by
    have hy := mass_bound hδ h
    have hz := (mul_le_mul_of_nonneg_right hd' (Cube.pr_range _).1).trans hy
    change 64*(n:ℝ)*pr (fun s => P (mixed z a s)) ≤ 8 at hz
    linarith only [hz]
  obtain ⟨h₁,h₂⟩ := select z a P hx
  exact ⟨M,hM,v,fun j => le_of_not_gt (h₁ j),h₂⟩

#print axioms previous
end Cyclic.Orders.Joint.Test
end
