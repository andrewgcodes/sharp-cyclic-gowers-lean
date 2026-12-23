import OrdersArityReselect

/-! The desired observation concerns the signal.
Its arity is one more than that of the graph, and its
dimension exponent is exactly the number of graph labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}


def Readout {p : ℕ} [Fact (Nat.Prime p)] (d C n : ℕ) (f : ZMod p → ℝ) : Prop :=
  ∃ g : X p (d+2) → ℂ, Observes (C*n^(d+1)) (C*n) g ∧
    eps (C*n) ≤ ‖𝔼 h, avg (fun x => (f x:ℂ)) h * g h‖

def Signal (d : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ},
      unit f → eps n ≤ Gowers.U (d+3) (fun x => (f x:ℂ)) → Readout d C n f

def SelectedTest (d : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ}
      {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p},
      unit f → Selected d n f E ξ → Readout d C n f

def Scaled (d b : ℕ) : Prop :=
  ∃ C n₀ : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → n₀ ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ},
      unit f → eps (t^b) ≤ Gowers.U (d+3) (fun x => (f x:ℂ)) → Readout d C (t^b) f

theorem Readout.enlarge {p : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℝ}
    (h : Readout d C m f) (hk : m ≤ K*n) : Readout d (C*K^(d+1)) n f := by
  have hd : C*m^(d+1) ≤ C*K^(d+1)*n^(d+1) := by
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
  have hn : C*m ≤ C*K^(d+1)*n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hk.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)))
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,⟨hg.1,?_⟩,(eps_le hn).trans he⟩
  intro a z
  exact Block.mono (g:=fun x => g (fun i => a i + (commonSlope (d+2)*x+z)))
    (k:=d+2) (D:=C*m^(d+1)) (n:=C*m) (hg.2 a z) hd hn

#print axioms Readout.enlarge

end Cyclic.Orders.Joint.Arity
end
