import OrdersFibreFlagDefs
import OrdersFibreExactFour
import OrdersFibreExactFourRadix

/-! Each initial frequency supplies t^(r-1)+1 ordinary frequencies.
Their successive ratios are integral, so all centered equalities used
in the differential calculation hold over the reals. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open NearFour.Exact (Kernel Bohr InBox center)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n r L A C t : ℕ}

namespace Narrow
open NearFour.Exact.ProductKernel (eps_antitone shift_bits)

lemma lengths (hr : 2 ≤ r) (ht : 2 ≤ t) (hC : 2*A+2*r+25 ≤ C) (hd : d ≤ A*t^(r+1)) :
    d * (t^(r-1)+1) ≤ C*t^(2*r) ∧ d * (t^(r-1)+1) ≤ 2^(C*t^2) := by
  have hp : 0 < t := by omega
  have he : d * (t^(r-1)+1) ≤ 2*A*t^(2*r) := by
    have ht' : t^(r-1)+1 ≤ 2*t^(r-1) := by
      have := Nat.one_le_pow (r-1) t hp
      omega
    apply (Nat.mul_le_mul hd ht').trans_eq
    rw [show 2*r = (r+1)+(r-1) by omega,pow_add]
    ring
  refine ⟨he.trans (Nat.mul_le_mul_right _ (by omega)),he.trans ?_⟩
  have hle := Nat.mul_le_mul (Nat.lt_two_pow_self (n := 2*A)).le
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le (2*r))
  rw [← pow_mul,← pow_add] at hle
  apply hle.trans
  apply Nat.pow_le_pow_right (by decide)
  have h₁ := Nat.le_mul_of_pos_right (2*A) (by positivity : 0 < t^2)
  have h₂ := Nat.mul_le_mul_left (2*r) (show t ≤ t^2 from Nat.le_self_pow (by decide) _)
  rw [Nat.mul_comm t (2*r)]
  exact (Nat.add_le_add h₁ h₂).trans (by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))

lemma resolution (hr : 2 ≤ r) (ht : 2 ≤ t) (ha : 1 ≤ A) (hC : 2*A ≤ C) :
    let M := (2:ℕ)^(A*t^2)
    (M:ℝ)*eps (C*t^2) ≤ eps (A*t^2) ∧ (M:ℝ)*eps (C*t^2) < 1/2 ∧
      1/(M:ℝ)^(t^(r-1)) = eps (A*t^(r+1)) := by
  have hn : 2 ≤ A*t^2 :=
    (ht.trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_left _ ha)
  have h₀ : A*t^2 + A*t^2 ≤ C*t^2 := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  dsimp only
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_left (eps_antitone h₀)
    (by positivity : (0:ℝ) ≤ 2^(A*t^2))
  rw [shift_bits] at h₁
  refine ⟨h₁,(h₁.trans (eps_antitone hn)).trans_lt (by norm_num [eps]),?_⟩
  rw [← pow_mul, Nat.mul_assoc, ← pow_add, show 2+(r-1)=r+1 by omega, eps]

end Narrow

theorem narrow_at (hr : 2 ≤ r) (ha : 1 ≤ A) (hC : 2*A+2*r+25 ≤ C) : NarrowAt r A C := by
  intro p t d Q _ ht hQ hQp hM hd U
  let M := 2^(A*t^2)
  let V := NearFour.Exact.Radix.expand U Q M (t^(r-1))
  have hc : 25 ≤ C := by omega
  have hn : 2 ≤ C*t^2 :=
    (show 2 ≤ C by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) _))
  obtain ⟨hsize,hside⟩ := Narrow.lengths hr ht hC hd
  have hker := NearFour.Exact.ProductKernel.good_kernel hn hside V
  have hbudget : 25*(C*t^2) ≤ C^2*t^2 := by
    rw [sq C,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C hc)
  refine ⟨_,V,_,hsize,hker.enlarge hbudget,fun y hy => ?_⟩
  obtain ⟨hs,hl,he⟩ := Narrow.resolution hr ht ha (show 2*A ≤ C by omega)
  obtain ⟨hv,u,hu,h₁,h₂⟩ := NearFour.Exact.Radix.divided (by positivity) hl hQ hQp hM hy
  rw [he] at hu
  exact ⟨hv.mono hs,u,hu,h₁,h₂⟩

theorem narrow_kernel_ge (r A : ℕ) (hr : 2 ≤ r) (ha : 1 ≤ A) :
    ∃ C : ℕ, A ≤ C ∧ NarrowAt r A C :=
  ⟨2*A+2*r+25,by omega,narrow_at hr ha le_rfl⟩

#print NarrowAt
#check @narrow_at
#print axioms narrow_kernel_ge
end Cyclic.Orders.Flag
end
