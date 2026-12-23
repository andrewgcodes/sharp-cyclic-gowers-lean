import OrdersRadixSeamCount
import OrdersControlPaley

/-! Sum the losses over all rows first. One common cut works
for the entire list, with no independence assumption on its entries
and no condition on atoms of the law. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {m n U : ℕ} {Ω I : Type} [Fintype Ω] [Fintype I]


def misses (f : Ω → I → ℝ) (i : Fin m) (x : Ω) :=
  ∃ j, ¬ClearAt (seam i) (f x j) (clearance m)

lemma misses_sum (μ : Law Ω) (m : ℕ) (f : Ω → I → ℝ) :
    ∑ i : Fin m, μ.probability (misses f i) ≤ (Fintype.card I : ℝ) := by
  refine (sum_le_sum (s:=univ) fun i _ => Geometric.union_bound μ
    (fun j x => ¬ClearAt (seam i) (f x j) (clearance m))).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) fun j _ => seam_probability μ m (fun x => f x j)).trans_eq ?_
  simp

theorem common_cut (μ : Law Ω) (f : Ω → I → ℝ) (hm : 0 < m)
    (hb : 100*Fintype.card I ≤ m) :
    ∃ i : Fin m, μ.probability (misses f i) ≤ 1/100 := by
  by_contra! h
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hlt := (sum_lt_sum_of_nonempty hu (fun i _ => h i)).trans_le (misses_sum μ m f)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
  have hr : 100*(Fintype.card I : ℝ) ≤ (m:ℝ) := by exact_mod_cast hb
  linarith

#print axioms misses_sum
#print axioms common_cut

end Cyclic.Orders.Joint.Radix
end
