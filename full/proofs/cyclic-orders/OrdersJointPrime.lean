import OrdersJointTransfer
import OrdersExactFour

/-! Induct on the order of the prime norm while retaining the
ability to suspend on every requested block. The prime threshold
is taken after the incoming precision and before the signal. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false

def Prime (k : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ}, Bdd f →
    eps (A*n) ≤ U (k+1) f →
    ∃ g, Block k (C*n^(k-1)) (C*n) g ∧ Bdd g ∧ eps (C*n) ≤ corr f g

def Restart (k : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ}, Bdd f →
    eps (A*n) ≤ U (k+1) f →
    ∃ W, Block k (C*n^(k-1)) (C*n) W ∧ Bdd W ∧ eps (C*n) ≤ U k (fun x => f x * W x)

lemma bounded_mul {p : ℕ} {f g : ZMod p → ℂ} (hf : Bdd f) (hg : Bdd g) :
    Bdd (fun x => f x * g x) := by
  intro x
  rw [norm_mul]
  exact mul_le_one₀ (hf x) (norm_nonneg _) (hg x)

theorem Prime.next {k : ℕ} (H : Prime k) (hs : Restart (k+1)) : Prime (k+1) := by
  intro A hA
  obtain ⟨B,hB,h⟩ := hs A hA
  obtain ⟨C,_,hh⟩ := H B hB
  let J := B+C
  refine ⟨J+J+1,by omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := h n hn
  obtain ⟨R,hR⟩ := hh n hn
  refine ⟨max P R,?_⟩
  intro p _ hp f hf hu
  obtain ⟨W,hW,hb,hU⟩ := hP (le_of_max_le_left hp) hf hu
  obtain ⟨g,hg,hg',hc⟩ := hR (le_of_max_le_right hp) (bounded_mul hf hb) hU
  have hi : B ≤ J := Nat.le_add_right ..
  have hj : C ≤ J := Nat.le_add_left ..
  have hl : n^(k-1) ≤ n^(k+1-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₁ : Block (k+1) (J*n^(k+1-1)) (J*n) W := Block.mono hW (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hi)
  have h₂ : Block (k+1) (J*n^(k+1-1)) (J*n) g := Block.mono (Block.relax hg (Nat.le_succ k)) (Nat.mul_le_mul hj hl) (Nat.mul_le_mul_right _ hj)
  refine ⟨_,Block.mono (Block.mul h₁ h₂ hb hg') ?_ ?_,bounded_mul hb hg',?_⟩
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [add_mul (J+J) 1,one_mul,add_mul J J]
    omega
  apply (eps_le (Nat.mul_le_mul_right _ (by omega : C ≤ J+J+1))).trans
  simpa only [corr,mul_assoc] using hc

theorem prime_four : Prime 3 := by
  intro A hA
  have hp : NearFour.PrimeRate 8 16 :=
    NearFour.complex_rate (NearFour.Exact.real_four NearFour.Exact.measured_packet
      (NearFour.Exact.quadratic_of NearFour.Exact.relative_graph
        NearFour.Exact.symmetric_graph NearFour.Exact.integrate))
  obtain ⟨C,hC,H⟩ := hp A hA
  refine ⟨C*(2^8)^2,by omega,fun n hn => ?_⟩
  obtain ⟨t,ht,hle,hhi⟩ := NearFour.Parameter.round_up (by decide : 1 ≤ 8) hn
  obtain ⟨P,hP⟩ := H t ht
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  obtain ⟨g,hg,hb,hc⟩ := hP hp hf ((eps_le (Nat.mul_le_mul_left A hle)).trans hu)
  have hdim : C*t^16 ≤ C*(2^8)^2*n^2 := by
    rw [show t^16 = (t^8)^2 from pow_mul t 8 2,mul_assoc C,←mul_pow]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left hhi 2)
  have hbits : C*t^8 ≤ C*(2^8)^2*n := by
    rw [mul_assoc C]
    exact Nat.mul_le_mul_left C (hhi.trans (Nat.mul_le_mul_right n (by decide)))
  exact ⟨g,NearFour.Block.mono hg hdim hbits,hb,(eps_le hbits).trans hc⟩

#print axioms prime_four
#print axioms Prime.next
end Cyclic.Orders.Joint
end
