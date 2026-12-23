import OrdersJointRate
import OrdersBracketFlagRestart

/-! A single common slope suffices for the upper tests.
All translates are required before the diagonal averaging choice. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false

open Cyclic.Orders.Flag (X avg diagProduct)

def Observes {p k : ℕ} [Fact (Nat.Prime p)] (D n : ℕ) (g : X p k → ℂ) : Prop :=
  Bdd g ∧ ∀ a : X p k, ∀ b : ZMod p,
    Block k D n (fun x => g (fun i => a i + (commonSlope k*x+b)))

theorem Observes.product {p k D n : ℕ} [Fact (Nat.Prime p)] {g : X p k → ℂ}
    (h : Observes D n g) (a : X p k) (b : Fin (copiesDiag k) → ZMod p) :
    Block k (copiesDiag k*D) (n+copiesDiag k) (diagProduct g a b) ∧ Bdd (diagProduct g a b) := by
  have hpos : 0 < copiesDiag k := by unfold copiesDiag; positivity
  let _ : NeZero (copiesDiag k) := ⟨hpos.ne'⟩
  let F := fun j x => twist k (g (fun i => a i + (commonSlope k*x+b j)))
  have hf (j) : Bdd (F j) := fun x => by unfold F; rw [norm_twist]; exact h.1 _
  have hB (j) : Block k D n (F j) := by
    unfold F twist
    by_cases he : k%2 = 0
    · simp only [he,if_true]
      exact h.2 a (b j)
    simp only [he,if_false]
    exact Block.conj (g:=fun x => g (fun i => a i + (commonSlope k*x+b j))) (h.2 a (b j))
  constructor
  · intro N _ t q
    simpa only [Fintype.card_fin,sum_const,card_univ,smul_eq_mul,diagProduct,F] using
      (Block.prod_bound (d := fun _ => D) (r := copiesDiag k)
        (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le) hB hf t q)
  intro x
  rw [diagProduct,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hf j x)

theorem diagonal {k p D n m : ℕ} [Fact (Nat.Prime p)] (hk : 1 ≤ k) (hp : k < p)
    {f : ZMod p → ℂ} (hf : Bdd f) {g : X p k → ℂ} (hg : Observes D n g)
    (h : eps m ≤ ‖𝔼 v, avg f v * g v‖) :
    ∃ W, Block k (copiesDiag k*D) (n+copiesDiag k) W ∧ Bdd W ∧
      eps (m*copiesDiag k) ≤ U k (fun x => f x * W x) := by
  obtain ⟨a,b,hu⟩ := Flag.diagonal_restart hk hp hf g
  obtain ⟨hb,hb'⟩ := hg.product a b
  rw [eps_pow]
  exact ⟨_,hb,hb',(pow_le_pow_left₀ (eps_pos m).le h _).trans hu⟩

def Exterior (k : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ}, Bdd f →
    eps (A*n) ≤ U (k+1) f →
    ∃ g : X p k → ℂ, Observes (C*n^(k-1)) (C*n) g ∧ eps (C*n) ≤ ‖𝔼 h, avg f h * g h‖

theorem Exterior.restart {k : ℕ} (h : Exterior k) (hk : 1 ≤ k) : Restart k := by
  intro A ha
  obtain ⟨B,hB,H⟩ := h A ha
  let c := copiesDiag k
  let C := B+c+c*B
  refine ⟨C,by unfold C;omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H n hn
  refine ⟨max P (k+1),?_⟩
  intro p _ hp f hf hu
  obtain ⟨g,hg,he⟩ := hP (le_of_max_le_left hp) hf hu
  obtain ⟨W,hW,hb,hU⟩ := diagonal hk (le_of_max_le_right hp) hf hg he
  have hj : c*B ≤ C := Nat.le_add_left ..
  refine ⟨W,Block.mono hW ?_ ?_,hb,(eps_le ?_).trans hU⟩
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hj
  · change B*n+c ≤ (B+c+c*B)*n
    rw [Nat.add_mul (B+c) (c*B),Nat.add_mul B c]
    have := Nat.le_mul_of_pos_right c (by omega : 0 < n)
    omega
  · rw [Nat.mul_comm (B*n),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hj

theorem combined_five_of_exterior (h : Exterior 4) : Goal.Combined 5 :=
  combined_five_of_restart (h.restart (by decide))

#print axioms diagonal
#print axioms combined_five_of_exterior
end Cyclic.Orders.Joint
end
