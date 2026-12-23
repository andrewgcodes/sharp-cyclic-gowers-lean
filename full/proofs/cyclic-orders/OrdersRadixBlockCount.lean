import OrdersRadixBlocksClose

/-! Summing the dimensions of a linear number of models
raises the scale exponent by one. A layer above the step stays empty. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}
open Sharp (eps)
open Response (Point)
variable {a r j : ℕ} {width : Fin r → ℕ} {axis : Fin r → Fin 3}
  {q : (i : Fin r) → Low p → Fin (width i) → ℝ} {E : Point (ZMod p) → Prop}
  {M : Measurements p P width}
open ArrayLift (Layer)
variable {k l : ℕ}


lemma count_blocks {f : Fin r → Fin (U*n) → ℕ}
    (h : ∀ i j, f i j ≤ A*n^k) :
    (∑ i, ∑ j, f i j) ≤ r*U*A*n^(k+1) := by
  refine le_trans (Finset.sum_le_sum (s:=univ)
    fun i _ => Finset.sum_le_sum (s:=univ) fun j _ => h i j) ?_
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_succ]
  exact le_of_eq (by ring)

lemma empty_layer [NeZero P] [NeZero p] {S : ι → Low p → ZMod P → ℂ}
    (J : JointReadout k A L n S) (hl : k < l) :
    Fintype.card (Layer J.model.w l) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun i => ?_⟩
  exact hl.not_ge (i.property.trans ((J.model.degree i.val).trans_eq J.step))

variable [NeZero P] [NeZero p]

def blockDimension (D : M.Blocks a U B n j z) :=
  ∑ i, ∑ t, ((D i).block t).dim

def blockLayer (D : M.Blocks a U B n j z) (l : ℕ) :=
  ∑ i, ∑ t, Fintype.card (Layer ((D i).block t).model.w l)

theorem block_dimension (D : M.Blocks a U B n j z) :
    blockDimension D ≤ r*U*blockCost a r B*n^3 :=
  count_blocks (f:=fun i t => ((D i).block t).dim) (k:=2)
    (fun i t => ((D i).block t).size)

#print axioms count_blocks
#print axioms empty_layer
#print axioms block_dimension

end Cyclic.Orders.Joint.Radix
end
