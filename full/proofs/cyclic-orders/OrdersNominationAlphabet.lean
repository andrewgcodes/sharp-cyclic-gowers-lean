import OrdersStarResponse

/-! The measured alphabet is contained in a single integer box
for both orientations. Its cardinality counts measurements
rather than written words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour.Anchor (box mem_box card_box)
open Denom.Exact (IBox ev)
variable {V J : Type} [Fintype J] [AddCommGroup V] {n p d k r s : ℕ}

def alphabet (n : ℕ) (U : Fin d → V) : Finset V :=
  (box d (2^n)).image (ev U)

lemma mem_alphabet {v : V} {U : Fin d → V} : v ∈ alphabet n U ↔ IBox n U v := by
  simp only [alphabet,mem_image,mem_box,IBox]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem alphabet_bound (U : Fin d → V) (n : ℕ) :
    (alphabet n U).card ≤ 2^((n+2)*d) := by
  unfold alphabet
  apply card_image_le.trans
  rw [card_box,pow_mul,pow_add]
  have : 1 ≤ (2:ℕ)^n := Nat.one_le_two_pow
  exact Nat.pow_le_pow_left (by omega) _

namespace Plane
variable [Module ℝ V] {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
    (M : Plane p r s d n A q)

theorem vanishing (z : J → ZMod p × ZMod p) (w : J → ℤ) (hw : cost w ≤ 2^k)
    (ha : ∀ j, w j ≠ 0 → A (z j)) (ht : eval (M.T ∘ z) w = 0) :
    eval (Function.uncurry q ∘ z) w ∈ alphabet (k+2*n) M.U := by
  obtain ⟨e,_,hb,hi,he⟩ := M.measure 0 (Fin.elim0 : Fin 0 → Index r s → ℝ) z w hw ha
  rw [ht,map_zero,sub_zero] at hi
  obtain ⟨c,hc,hec⟩ := int_vector hi hb
  refine mem_alphabet.mpr ⟨c,hc,?_⟩
  rw [he,ht]
  change read M.P 0 + (∑ i, e i • M.U i) = ev M.U c
  rw [read_zero,zero_add]
  apply sum_congr rfl
  intro i _
  rw [← hec,Int.cast_smul_eq_zsmul]

theorem right_letters (a : ZMod p) (x : J → ZMod p) (w : J → ℤ) (hw : cost w ≤ 2^k)
    (ha : ∀ j, w j ≠ 0 → A (a,x j)) (hy : eval (fun j => aug (M.Y (x j))) w = 0) :
    eval (fun j => q a (x j)) w ∈ alphabet (k+2*n) M.U := by
  apply M.vanishing (fun j => (a,x j)) w hw ha
  exact (right_sum (aug (M.Z a)) (fun j => aug (M.Y (x j))) w).trans
    (by rw [hy];exact map_zero (rightMul _))

theorem left_letters (a : ZMod p) (x : J → ZMod p) (w : J → ℤ) (hw : cost w ≤ 2^k)
    (ha : ∀ j, w j ≠ 0 → A (x j,a)) (hz : eval (fun j => aug (M.Z (x j))) w = 0) :
    eval (fun j => q (x j) a) w ∈ alphabet (k+2*n) M.U := by
  apply M.vanishing (fun j => (x j,a)) w hw ha
  exact (left_sum (fun j => aug (M.Z (x j))) (aug (M.Y a)) w).trans
    (by rw [hz];exact map_zero (leftMul _))

#print axioms left_letters
#print axioms right_letters
end Plane
#print axioms alphabet_bound
end Cyclic.Orders.Joint.Menu
end
