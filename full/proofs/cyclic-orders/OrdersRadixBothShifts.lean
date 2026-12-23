import OrdersRadixLabelBudget

/-! Include the zero shift and the requested shift for each
observation in the same experiment. Every successful site
keeps the lower bound on its actual coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n j l q : ℕ} {z : Seed P} {C : I → ℕ} {D R : I → Low p → Prop}
    {β : I → Low p → ZMod P} {W : I → Low p → ZMod P → ℂ}
    {A : I → Low p → ℂ} {b : X → I → Low p} {u : X → I → ZMod P}


def Tested [NeZero P] (j l q : ℕ) (z : Seed P)
    (W : I → Low p → ZMod P → ℂ) (β : I → Low p → ZMod P) (A : I → Low p → ℂ)
    (b : X → I → Low p) (u : X → I → ZMod P) (x : X) :=
  ∀ i, eps l ≤ ‖A i (b x i)‖ ∧
    Success (length (j+1) (tolerance l q)) z (W i (b x i)) (β i (b x i))
      (A i (b x i)) (u x i) (eps (tolerance l q))

lemma both_count (hj : Fintype.card I ≤ 2^j) : Fintype.card (I × Bool) ≤ 2^(j+1) := by
  rw [Fintype.card_prod,Fintype.card_bool,pow_succ]
  exact Nat.mul_le_mul_right 2 hj

theorem test_both [NeZero p] [Fact (Nat.Prime P)] (μ : Law X)
    (h : ∀ i, Measured (C i) n (D i) (β i) (R i) (W i) (A i))
    (hj : Fintype.card I ≤ 2^j) (hl : ∀ i, C i*n+1 ≤ l)
    (hp : length (j+1) (tolerance l q) ≤ P)
    (hb : ∀ x, 0 < μ.mass x → ∀ i, R i (b x i)) (u : X → I → ZMod P) :
    ∃ z : Seed P, 99/100 ≤ μ.probability (Tested j l q z W β A b u) := by
  let _ : NeZero (length (j+1) (tolerance l q)) := ⟨(length_pos _ _).ne'⟩
  let pair := fun x (t : I × Bool) => if t.2 then u x t.1 else 0
  obtain ⟨z,hz⟩ := joint_probes (I:=I × Bool) μ hp
    (Sharp.Select.eps_pos (tolerance l q)) (length_budget (both_count hj) _)
    (C:=fun t => C t.1) (D:=fun t => D t.1) (R:=fun t => R t.1)
    (β:=fun t => β t.1) (W:=fun t => W t.1) (A:=fun t => A t.1)
    (fun t => h t.1) (fun x t => b x t.1) pair (fun x hx t => hb x hx t.1)
  refine ⟨z,(by norm_num : (99:ℝ)/100 = 1-1/100).trans_le (hz.trans ?_)⟩
  apply μ.avg_mono
  intro x hx
  split
  next hs =>
    have hgood : Tested j l q z W β A b u x := by
      intro i
      exact ⟨(Sharp.Select.eps_mono (hl i)).trans ((h i).2.2.2 _ (hb x hx i)).2.1,
        measured_success (hs (i,false)) (hs (i,true))⟩
    rw [if_pos hgood]
  next => split <;> norm_num

#print axioms both_count
#print axioms test_both

end Cyclic.Orders.Joint.Radix
end
