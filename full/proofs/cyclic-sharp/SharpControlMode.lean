import SharpControlModeChart

/-!
# A kernel factor with quadratic dimension from the passive mode data

The unrestricted anchor form contributes its entire passive dimension,
once. Each low-rank middle form costs at most its rank on the original
horizontal kernel. The section need not preserve the initial lattice.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d k N D : ℕ} (G : Model d) (χ : Z (count G 3))
  (l₀ : MidFreq G) {W : Submodule ℚ (LabelQ G)} (β : Nil.FinBasis W)
  {Tf : Submodule ℚ (VecQ (count G 1))}

lemma dimension (P : PassiveProjection G χ Tf k) (ha : (M G χ).rank ≤ N)
    (hw : finrank ℚ W ≤ N) (hk : k ≤ D)
    (hr : ∀ i, Nil.rankOn (Mrat G χ).ker (form G (β i).val) ≤ N) :
    Sparse.Shift.dim (Fin k) (fun i =>
      (matrix G χ l₀ β P i - (matrix G χ l₀ β P i)ᵀ).rank) (M G χ).rank ≤
      8*(N+1)^2 + 3*D := by
  have hsum : ∑ i, Nil.rankOn (Mrat G χ).ker (form G (β i).val) ≤ N*N := by
    apply le_trans (sum_le_sum (s := univ) (fun i _ => hr i))
    simpa using Nat.mul_le_mul_right N hw
  have hcost := Nil.compatible_sum (compatible G χ l₀ β P) hsum
  rw [Fintype.card_fin] at hcost
  rw [Sparse.Shift.dim_eq,Fintype.card_fin,Fintype.card_option,Fintype.card_fin]
  have h₁ := Nat.mul_le_mul (Nat.add_le_add_right hw 1) (Nat.add_le_add_left ha 1)
  have h₂ := (Nat.div_le_self ((M G χ).rank*((M G χ).rank+1)) 2).trans
    (Nat.mul_le_mul ha (Nat.add_le_add_right ha 1))
  nlinarith only [hcost,h₁,h₂,ha,hk]

theorem of_rank (U : Split (M G χ))
    (ha : (M G χ).rank ≤ N) (hw : finrank ℚ W ≤ N)
    (hr : ∀ i, Nil.rankOn (Mrat G χ).ker (form G (β i).val) ≤ N)
    (hi : (Mrat G χ).range ≤ W)
    (ht : Tf ≤ (Mrat G χ).ker) (hd : Nil.codim Tf ≤ D)
    (hb : ∀ x ∈ Tf, ∀ l ∈ W, ∀ y, form G l x y = 0)
    (ho : ∀ x ∈ Tf, ∀ y, obstructionRat G χ l₀ x y = 0) :
    Transfer.KernelModel G (K G χ l₀ W (realSpace Tf)) (8*(N+1)^2 + 3*D) := by
  obtain ⟨P⟩ := passive_projection G χ ht
  have hk : finrank ℚ (Mrat G χ).ker - finrank ℚ Tf ≤ D := by
    have := Nil.codim_add Tf
    have := (Mrat G χ).ker.finrank_le
    omega
  exact kernel_model G χ l₀ β U P (radical_of_rat G χ hi ht hb)
    (obstruction_zero G χ l₀ ho) (dimension G χ l₀ β P ha hw hk hr)

#print axioms dimension
#print axioms of_rank
end Cyclic.Sharp.Vertical.SparseChart
