import OrdersFibreExactFour
import OrdersFibreExactFourRadix

/-! Narrow a divided list by t² extra levels at the ordinary radix.
The resulting spectral width still has only O(t^8) bits. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

namespace Radix
variable {A C t : ℕ}

lemma lengths (ht : 2 ≤ t) (hC : 2*A+25 ≤ C) (hd : d ≤ A*t^10) :
    d * (t^2+1) ≤ C*t^12 ∧ d * (t^2+1) ≤ 2^(C*t^8) := by
  have hp : 0 < t := by omega
  have he : d * (t^2+1) ≤ 2*A*t^12 := by
    have ht' : t^2+1 ≤ 2*t^2 := by have := Nat.one_le_pow 2 t hp; omega
    exact (Nat.mul_le_mul hd ht').trans_eq (by ring)
  refine ⟨he.trans (Nat.mul_le_mul_right _ (by omega)),he.trans ?_⟩
  have hle := Nat.mul_le_mul (Nat.lt_two_pow_self (n := 2*A)).le
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le 12)
  rw [← pow_mul,← pow_add] at hle
  have ht' : t ≤ t^8 := Nat.le_self_pow (by decide) _
  have h₁ := Nat.le_mul_of_pos_right (2*A) (by positivity : 0 < t^8)
  have h₂ := Nat.mul_le_mul_right (t^8) hC
  rw [add_mul] at h₂
  exact hle.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma resolution (ht : 2 ≤ t) (ha : 1 ≤ A) (hC : 2*A+25 ≤ C) :
    let M := (2:ℕ)^(A*t^8)
    (M:ℝ)*eps (C*t^8) ≤ eps (A*t^8) ∧ (M:ℝ)*eps (C*t^8) < 1/2 ∧
      1/(M:ℝ)^(t^2) = eps (A*t^10) := by
  have ht' : t ≤ t^8 := Nat.le_self_pow (by decide) _
  have hn : 2 ≤ A*t^8 := (ht.trans ht').trans (Nat.le_mul_of_pos_left _ ha)
  have h₀ : A*t^8 + A*t^8 ≤ C*t^8 := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  dsimp only
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_left (ProductKernel.eps_antitone h₀)
    (by positivity : (0:ℝ) ≤ 2^(A*t^8))
  rw [ProductKernel.shift_bits] at h₁
  refine ⟨h₁,(h₁.trans (ProductKernel.eps_antitone hn)).trans_lt (by norm_num [eps]),?_⟩
  rw [← pow_mul, Nat.mul_assoc, ← pow_add, eps]

end Radix

theorem narrow_at {A C : ℕ} (ha : 1 ≤ A) (hC : 2*A+25 ≤ C) : NarrowAt A C := by
  intro p t d Q _ ht hQ hQp hM hd U
  let M := 2^(A*t^8)
  let V := Radix.expand U Q M (t^2)
  have hc : 25 ≤ C := by omega
  have hn : 2 ≤ C*t^8 :=
    (show 2 ≤ C by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) _))
  obtain ⟨hsize,hside⟩ := Radix.lengths ht hC hd
  have hker := ProductKernel.good_kernel hn hside V
  have hbudget : 25*(C*t^8) ≤ C^2*t^8 := by
    rw [sq,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C hc)
  refine ⟨_,V,_,hsize,hker.enlarge hbudget,fun y hy => ?_⟩
  obtain ⟨hs,hl,he⟩ := Radix.resolution ht ha hC
  obtain ⟨hv,u,hu,h₁,h₂⟩ := Radix.divided (by positivity) hl hQ hQp hM hy
  rw [he] at hu
  exact ⟨hv.mono hs,u,hu,h₁,h₂⟩

theorem narrow_kernel_ge (A : ℕ) (ha : 1 ≤ A) : ∃ C : ℕ, A ≤ C ∧ NarrowAt A C :=
  ⟨2*A+25,by omega,narrow_at ha le_rfl⟩

theorem narrow_kernel (A : ℕ) (ha : 1 ≤ A) : ∃ C : ℕ, 1 ≤ C ∧ NarrowAt A C :=
  ⟨2*A+25,by omega,narrow_at ha le_rfl⟩

#print NarrowAt
#print axioms narrow_at
#print axioms narrow_kernel_ge
#print axioms narrow_kernel
end Cyclic.Orders.NearFour.Exact
end
