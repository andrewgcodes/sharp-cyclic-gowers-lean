import OrdersApexNearFourGroup
import OrdersLayersQuantPoly
import OrdersCoordQuantLocal

/-! Bounds on raw products are uniform in the number of sites.
Small quotient distance yields a single displacement and an integral
tuple, with the same matrix support and shared entries. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pattern
open Finset
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]

lemma read_bound {x : Vec (P.dim m)} (hx : ‖x‖ ≤ 1) (t : Fin m) (i j : ι) :
    ‖P.read m x t i j‖ ≤ 1 := by
  by_cases h : P.edge i j
  · rw [P.read_key m _ _ h]
    exact (norm_le_pi_norm _ _).trans hx
  rw [P.read_off m _ _ h]
  split <;> simp

lemma join_bound (x y : Vec (P.dim m)) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(P.raw m).mul x y‖ ≤ (Fintype.card ι:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  refine P.keys m ?_
  intro t i j h
  change ‖P.join m x y (P.key m t i j h)‖ ≤ _
  rw [← P.read_key m (P.join m x y) t h,P.read_join,Pi.mul_apply,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun a _ => ?_)).trans_eq
    (show (∑ _a : ι, (1:ℝ)) = Fintype.card ι by simp))
  rw [norm_mul]
  exact mul_le_one₀ (P.read_bound m hx t i a) (norm_nonneg _) (P.read_bound m hy t a j)

theorem chart_bound :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : Pattern ι) (m : ℕ) [NeZero m] {B : ℝ},
      2 ≤ B → (P.dim m:ℝ) ≤ B → (Fintype.card ι:ℝ) ≤ B →
      (P.model m).ChartBound (B^C) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖(P.raw m).encode x - (P.raw m).encode y‖ ≤ B^C * r^3 * ‖x-y‖) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖(P.raw m).decode x - (P.raw m).decode y‖ ≤ B^C * r^3 * ‖x-y‖) := by
  obtain ⟨C,hC,H⟩ := Nil.Raw.chartBound_poly_all 3
  refine ⟨C,hC,?_⟩
  intro ι _ _ P m _ B hB hd hi
  exact H hB hd (P.raw m) rfl (fun x y hx hy => (P.join_bound m x y hx hy).trans hi)

lemma entry_sub (x y : Vec (P.dim m)) (t : Fin m) (i j : ι) :
    |P.matrix m x t i j - P.matrix m y t i j| ≤
      ‖(P.raw m).encode x - (P.raw m).encode y‖ := by
  by_cases h : P.edge i j
  · rw [P.matrix_key m x t h,P.matrix_key m y t h]
    exact Coord.abs_coord_le ((P.raw m).encode x - (P.raw m).encode y) _
  rw [(P.valid_matrix m x).off _ _ _ h,(P.valid_matrix m y).off _ _ _ h,sub_self,abs_zero]
  exact norm_nonneg _

lemma entry_one (x : Vec (P.dim m)) (t : Fin m) (i j : ι) :
    |P.matrix m x t i j - (if i=j then 1 else 0)| ≤ ‖(P.raw m).encode x‖ := by
  simpa only [matrix_zero,Pi.one_apply,Matrix.one_apply,Nil.Raw.encode_zero,sub_zero] using
    P.entry_sub m x 0 t i j

theorem displace :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : Pattern ι) {R : ℝ}, 2 ≤ R → (P.dim 1:ℝ) ≤ R → (Fintype.card ι:ℝ) ≤ R →
      ∀ x y {δ : ℝ}, (P.model 1).dist x y ≤ δ → δ ≤ (R^C)⁻¹ →
      ∃ A Λ : Matrix ι ι ℝ, P.Valid 1 (fun _ => A) ∧ P.Valid 1 (fun _ => Λ) ∧
        (∀ i j, ∃ z : ℤ, Λ i j = (z:ℝ)) ∧
        (∀ i j, |A i j - (if i=j then 1 else 0)| ≤ R^C*δ) ∧
        A * P.matrix 1 x 0 = P.matrix 1 y 0 * Λ := by
  obtain ⟨a,ha,H⟩ := chart_bound
  refine ⟨a+a*5,by omega,?_⟩
  intro ι _ _ P R hR hd hi x y δ hδ hsmall
  obtain ⟨hc,henc,_⟩ := H P 1 hR hd hi
  have hp : 0 < R := by linarith
  have hs : (R^a)^((P.model 1).step+2) * δ < 1 := by
    rw [P.step,← pow_mul]
    refine (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_lt ?_
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by linarith) (by omega)
  obtain ⟨b,hb,hle⟩ := hc.stepBound.displacement
    ((mul_le_mul_of_nonneg_left hδ (by positivity)).trans_lt hs)
  have hle' := hle.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  have hb1 := hle'.trans hs.le
  obtain ⟨z,hz,he⟩ := Nil.Model.equiv_iff.mp hb.symm
  have hx : P.matrix 1 ((P.model 1).mul b x) = P.matrix 1 ((P.model 1).mul y z) := congrArg _ he.symm
  rw [matrix_mul,matrix_mul] at hx
  have heq (z : Vec (P.dim 1)) : P.Valid 1 (fun _ => P.matrix 1 z 0) := by
    rw [show (fun _ : Fin 1 => P.matrix 1 z 0) = P.matrix 1 z by
      funext i; rw [Subsingleton.elim i 0]]
    exact P.valid_matrix 1 z
  refine ⟨_,_,heq b,heq z,(P.matrix_integral 1 _).mp hz 0,?_,congrFun hx 0⟩
  intro i j
  have h := henc 1 le_rfl b 0 hb1 (by simp)
  rw [Nil.Raw.encode_zero,sub_zero,one_pow,mul_one,sub_zero] at h
  refine ((P.entry_one 1 b 0 i j).trans h).trans ?_
  refine (mul_le_mul_of_nonneg_left hle' (by positivity : 0 ≤ R^a)).trans_eq ?_
  rw [P.step,← mul_assoc,← pow_mul,← pow_add]

#print axioms join_bound
#print axioms chart_bound
#print axioms displace
end Cyclic.Orders.NearFour.Pattern
end
