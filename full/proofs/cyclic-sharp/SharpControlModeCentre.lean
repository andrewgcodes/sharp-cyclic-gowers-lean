import SharpControlModeLinear

/-! The retained central coordinates in a passive chart. Subtract the
diagonal half of the middle law and the cubic gauge from the anchor.
These formulas are weighted polynomials over the original coordinates. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Transfer Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d k m : ℕ} (G : Model d) (χ : Z (count G 3))
  (l₀ : MidFreq G) {W : Submodule ℚ (LabelQ G)} (β : Nil.FinBasis W)

abbrev Row (W : Submodule ℚ (LabelQ G)) := Option (Fin (finrank ℚ W))

def middle (g : Vec d) : Middle G :=
  part G 2 g - (2:ℝ)⁻¹ • C G (part G 1 g) (part G 1 g)

def testRow {m : ℕ} (b : VecQ m) : Vec m →ₗ[ℝ] ℝ where
  toFun y := realQ b ⬝ᵥ y
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

def center (g : Vec d) : Row G W → ℝ
  | none => pairing l₀ (middle G g) + pairing χ (part G 3 g) - q G χ (part G 1 g)
  | some i => testRow (β i).val (middle G g)

lemma weighted_neg {f : Vec d → ℝ} (h : Weighted G.w k f) :
    Weighted G.w k (fun g => -f g) := by
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul] using h.scale (-1)

lemma weighted_sub {f g : Vec d → ℝ} (hf : Weighted G.w k f) (hg : Weighted G.w k g) :
    Weighted G.w k (fun u => f u - g u) := by
  simpa only [sub_eq_add_neg] using hf.add (weighted_neg G hg)

lemma weighted_part (k : ℕ) (j : Fin (count G k)) :
    Weighted G.w k (fun g => part G k g j) :=
  .mono (place G k j).property.le (.coord _)

lemma weighted_cross {f : Vec m → Vec m → ℝ} (hf : Cross (fun _ => 1) k f)
    {p : Vec d → Vec m} (hp : ∀ j, Weighted G.w 1 (fun g => p g j)) :
    Weighted G.w k (fun g => f (p g) (p g)) := by
  induction hf with
  | zero => exact .zero
  | pair i j => exact (hp i).mul (hp j)
  | left i _ ih | right i _ ih => exact (hp i).mul ih
  | scale a _ ih => exact .scale a ih
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

lemma weighted_middle (j : Fin (count G 2)) : Weighted G.w 2 (fun g => middle G g j) := by
  have h := weighted_neg G (weighted_cross G (w₂_cross G j) (p := part G 1) (weighted_part G 1))
  have h' : Weighted G.w 2 (fun g => C G (part G 1 g) (part G 1 g) j) := by
    simpa only [w₂,Pi.neg_apply,neg_neg] using h
  simpa only [middle,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_inv,Rat.cast_ofNat] using
    weighted_sub G (weighted_part G 2 j) (h'.scale (2:ℚ)⁻¹)

lemma weighted_pairing (l : Z m) {p : Vec d → Vec m}
    (hp : ∀ i, Weighted G.w k (fun g => p g i)) :
    Weighted G.w k (fun g => pairing l (p g)) := by
  refine Weighted.sum (s := univ) (p := fun i g => (l i:ℝ) * p g i) ?_
  intro i _
  simpa only [Rat.cast_intCast] using (hp i).scale (l i)

lemma weighted_H {p : Vec d → Horiz G} (hp : ∀ i, Weighted G.w 1 (fun g => p g i)) :
    Weighted G.w 3 (fun g => H G χ (p g) (p g)) := by
  apply weighted_pairing G χ (p := fun g => F G (p g) (p g))
  intro i
  simpa only [w₃,Pi.neg_apply,neg_neg] using
    weighted_neg G (weighted_cross G (w₃_cross G i) hp)

lemma weighted_q : Weighted G.w 3 (fun g => q G χ (part G 1 g)) := by
  have h1 := weighted_H G χ (p := part G 1) (weighted_part G 1)
  have h2 := weighted_H G χ (p := fun g => -part G 1 g)
    (fun i => weighted_neg G (weighted_part G 1 i))
  simpa only [q,div_eq_inv_mul,Rat.cast_inv,Rat.cast_ofNat] using
    (h1.scale (3:ℚ)⁻¹).add (h2.scale (6:ℚ)⁻¹)

lemma weighted_center (i : Row G W) :
    Weighted G.w (Sparse.Shift.centerWt none i) (fun g => center G χ l₀ β g i) := by
  cases i with
  | none =>
    have h1 := weighted_pairing G l₀ (p := middle G) (weighted_middle G)
    have h2 := weighted_pairing G χ (p := part G 3) (weighted_part G 3)
    exact weighted_sub G ((h1.mono (by decide : 2 ≤ 3)).add h2) (weighted_q G χ)
  | some j =>
    exact Weighted.sum (s := univ) (p := fun i g => ((β j).val i:ℝ) * middle G g i)
      (fun i _ => (weighted_middle G i).scale _)

lemma center_zero : center G χ l₀ β 0 = 0 := by
  funext i
  exact (weighted_center G χ l₀ β i).vanish (G.level_zero 4)
    (by unfold Sparse.Shift.centerWt;split <;> decide)

#print axioms weighted_center
end Cyclic.Sharp.Vertical.SparseChart
