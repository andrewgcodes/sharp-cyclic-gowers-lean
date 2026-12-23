import OrdersReplicasLists

/-! Transfer the wider-rank intersection estimate to
replicas sampled at a fixed total. The hidden auxiliary list has
length measured independently of the sampling law. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


theorem family (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ n ≥ N, 2 ≤ n →
      ∀ (d d₀ : ℕ), d ≤ A*n^2 → d₀ ≤ A*n^3 → Three.Family 9 (A*n) n d d₀ (C*n^3) := by
  obtain ⟨C,N,hC,h⟩ := Wide.intersection 1 le_rfl A ha
  refine ⟨C*(1+A+A),N,Nat.mul_pos hC (by omega),?_⟩
  intro n hN hn d d₀ hd he J _ _ P Q
  have h₁ : d ≤ A*n^3 := hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (by decide)))
  have h₂ : d₀ ≤ A*n^4 := he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (by decide)))
  obtain ⟨j,U,hj,hu⟩ := h hN hn le_rfl (by simp) h₁ h₂ P Q
  refine ⟨j,U,hj.trans ?_,(by norm_num : (9:ℝ)/10 ≤ 99/100).trans (hu.trans (Cube.pr_mono ?_))⟩
  · rw [mul_assoc C]
    apply Nat.mul_le_mul_left
    rw [add_mul,add_mul,one_mul]
    apply Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) he)
    exact (Nat.mul_le_mul_right n hd).trans_eq (by ring)
  intro a ha v hv
  apply ha v
  intro i
  obtain ⟨x,y,hx,hy,he⟩ := hv i
  exact ⟨x,y,hx,hy,he.symm⟩

#print axioms family
end Cyclic.Orders.Joint.Replicas
end
