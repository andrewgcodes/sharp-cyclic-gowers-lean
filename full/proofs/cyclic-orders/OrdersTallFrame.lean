import OrdersTallResolve
import OrdersDenomExactFourNormalize
import OrdersShortFlag

/-! Use the uniform lattice basis theorem at the actual
word dimension. Its quadratic cost fits the label scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open Module
open NearFour.Exact.Periods
variable [Scale] {d m l n t B : ℕ} {U : Vec d}


open NearFour.Anchor
lemma frame_dim {t A : ℕ} (ht : 2 ≤ t) (hd : d ≤ A*t^wordExp) :
    d ≤ 2^((A+wordExp)*t^labelExp) := by
  calc
    d ≤ 2^A * (2^t)^wordExp :=
      hd.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul]
      have ht' : t ≤ t^labelExp := Nat.le_self_pow (by have := label_lower;omega) _
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
        ((Nat.mul_le_mul_right wordExp ht').trans_eq (Nat.mul_comm _ _))

theorem frames (A : ℕ) (hA : 1 ≤ A) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ t : ℕ, 2 ≤ t → ∀ {d : ℕ}, d ≤ A*t^wordExp →
      ∀ U : Vec d, ∃ r : ℕ, Nonempty (Frame (A*t^labelExp) (B*t^entropyExp) U r) := by
  obtain ⟨C,hC,h⟩ := Flag.seysen wordExp A hA
  refine ⟨(A+wordExp+C+A+7)*A,Nat.mul_pos (by omega) hA,?_⟩
  intro t ht d hd U
  obtain ⟨m,u,hu⟩ := encode U
  let p := 2^(A*t^labelExp+2)
  let r := finrank ℝ (Submodule.span ℝ (lattice u p : Set (E u p)))
  have hr : r ≤ d := dimension _ _
  have hr' := hr.trans hd
  obtain ⟨β,dual,hβ,hint,hrec,hpos,hb,he⟩ := h t ht hr' _ (discrete u p) rfl
  refine ⟨r,build hu (frame_dim ht hd) hr ?_ hβ hint hrec hpos hb he⟩
  have h₂ := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (show 0 < t by omega)
      (show 2 ≤ labelExp by have := label_lower; omega))
  have h₁ : (A+wordExp)*t^labelExp+C*t^2+A*t^labelExp+7 ≤ (A+wordExp+C+A+7)*t^labelExp := by
    have : 1 ≤ t^labelExp := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.add_mul] at h₂ ⊢
    omega
  exact (Nat.mul_le_mul h₁ hd).trans_eq (by rw [show t^entropyExp=t^labelExp*t^wordExp from pow_add ..];ring)

#print axioms frames

end Cyclic.Orders.Joint.Tall
end
