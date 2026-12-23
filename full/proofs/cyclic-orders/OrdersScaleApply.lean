import OrdersScaleProduct

/-! Evaluate a coefficient vector at a long integer vector.
The inverse scales cancel the large side lengths pointwise. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Rectify (Long Admissible Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    [Fintype J] {π : E →+ G} {R L : ℝ} {N : J → ℕ} {B : ℕ}

def evaluate (x : J → ℤ) : (J → G) →+ G where
  toFun y := ∑ i, x i • y i
  map_add' _ _ := by simp [smul_add,sum_add_distrib]
  map_zero' := by simp

omit [NormedSpace ℝ E] in
lemma sum_close (π : E →+ G) (R : ℝ) (v : J → G)
    (h : ∀ i, Close π R (v i)) : Close π (Fintype.card J*R) (∑ i, v i) := by
  unfold Close at h
  choose z hz he using h
  refine ⟨∑ i, z i,?_,by simp only [map_sum,he]⟩
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (s:=univ) (fun i _ => hz i)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

omit [NormedSpace ℝ E] in
theorem zsmul {a : ℤ} {N B : ℕ} (hN : 1 ≤ N) (_hR : 0 ≤ R)
    (ha : a.natAbs ≤ B*N) {y : G} (h : Close π (R/N) y) :
    Close π (B*R) (a • y) := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨a • z,?_,map_zsmul ..⟩
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  apply (norm_zsmul_le _ _).trans
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  apply (mul_le_mul (by exact_mod_cast ha : (a.natAbs:ℝ) ≤ B*N) hz (norm_nonneg _)
    (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem apply_close (hN : ∀ i, 1 ≤ N i) (hR : 0 ≤ R)
    {x : J → ℤ} (hx : ∀ i, (x i).natAbs ≤ B*N i)
    {y : J → G} (hy : Close (bundle π N) R y) :
    Close π (Fintype.card J*(B*R)) (evaluate x y) :=
  sum_close π _ _ (fun i => zsmul (hN i) hR (hx i) ((entries hN hR).mp hy i))

theorem apply_admissible {M : ℕ} (hN : ∀ i, 1 ≤ N i) (hR : 0 ≤ R)
    {x : J → ℤ} (hx : ∀ i, (x i).natAbs ≤ B*N i)
    {y : J → G} (hy : Admissible (bundle π N) M R y) :
    Admissible π M (Fintype.card J*(B*R)) (evaluate x y) := by
  obtain ⟨m,hm,hb,he⟩ := hy
  exact ⟨m,hm,hb,by rw [← map_nsmul]; exact apply_close hN hR hx he⟩

#print axioms apply_close
#print axioms apply_admissible
end Cyclic.Orders.Joint.Scale
end
