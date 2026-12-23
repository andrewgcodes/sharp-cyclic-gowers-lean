import OrdersDropIteration

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] {m r s n K : ℕ}

lemma final_residual (hs : 1 ≤ s) (hn : 2 ≤ n) (K : ℕ) :
    residual (K*n^s) ((K+1)*n) s = 0 := by
  have hk : K < (K+1)^s := lt_of_lt_of_le (Nat.lt_succ_self K)
    (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos K) hs)
  by_contra! h
  have h₁ := Nat.le_mul_of_pos_left (((K+1)*n)^s) (Nat.pos_of_ne_zero h)
  have h₂ := h₁.trans (residual_bound _ _ _)
  rw [mul_pow] at h₂
  exact (not_lt_of_ge h₂) (Nat.mul_lt_mul_of_pos_right hk (pow_pos (by omega) _))

def allowance (s : ℕ) := 2*(mult s+1)

def inputCost (s K : ℕ) :=
  1 + mult s*(K+1) + mult s*K + s*(K*(12*allowance s*(K+1)))

lemma inputCost_pos (s K : ℕ) : 1 ≤ inputCost s K := by unfold inputCost; omega

lemma commonInput (ih : Lower m r K) (hn : 2 ≤ n) (F : Tab (m+1) r H V)
    (hF : B (m+1) r n F) :
    let s := m+r+1
    let C := inputCost s K
    ∃ L : V →ₗ[ℚ] V, finrank ℚ (LinearMap.range (LinearMap.id-L)) ≤ C*n^(s+1) ∧
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℚ U) (_ : FiniteDimensional ℚ U)
        (T : Tab m r H U) (A : H → Prop) (M : H → U →ₗ[ℚ] V),
        finrank ℚ U ≤ C*n^s ∧ B m r (C*n) T ∧ eps (C*n) ≤ pr A ∧
        ∀ a, A a → E m r (C*n) (fun p x z => L (F (Fin.cons a p) x z) - M a (T p x z)) := by
  let s := m+r+1
  let C := inputCost s K
  have hC : C = 1 + mult s*(K+1) + mult s*K + s*(K*(12*allowance s*(K+1))) := rfl
  obtain ⟨⟨P⟩,R,hr,he⟩ := start ih hn F hF
  have hm : 0 < allowance s := by unfold allowance; omega
  have hN : 0 < (K+1)*n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨L,A,hL,hA,I,U,_,_,_,_,_,⟨p⟩⟩ := iterate P
    (by rw [add_mul,one_mul]; omega) hm hN R hr he s
  rw [final_residual (show 1 ≤ s by unfold s; omega) hn K] at p
  have hA' : pr (fun a => ¬ A a) ≤ 1/2 := by
    refine hA.trans ?_
    rw [div_le_iff₀ (by exact_mod_cast hm)]
    unfold allowance
    push_cast
    linarith
  obtain ⟨Z,_,_,_,T,A',M,hZ,hT,hA'',hM⟩ := single p hA'
  have ht : 1+mult s*((K+1)*n) ≤ C*n := by
    calc
      _ ≤ (1 + mult s*(K+1))*n := by rw [add_mul 1,one_mul,mul_assoc]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have ht' : mult s*((K+1)*n) ≤ C*n := by omega
  refine ⟨L,hL.trans ?_,Z,inferInstance,inferInstance,inferInstance,T,A',M,hZ.trans ?_,
    hT.mono ht',(emono ht).trans hA'',fun a ha => (hM a ha).mono ht'⟩
  · change s*(K*n^s*(12*allowance s*((K+1)*n))) ≤ C*n^(s+1)
    calc
      _ = (s*(K*(12*allowance s*(K+1))))*n^(s+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · change mult s*(K*n^s) ≤ C*n^s
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

end Cyclic.Orders.Drop
end
