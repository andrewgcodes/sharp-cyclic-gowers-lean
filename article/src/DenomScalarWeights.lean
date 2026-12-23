import DenomScalarSupport

/-! Two moment estimates for the weighted finite sample. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


def Resolves (P : Fin d → V) (h k : ℕ) (v : V) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ k ∧ IBox h P (m • v)

variable (χ : ι → Character V) (P : Fin d → V)

def mass (l : ℕ) : ℝ := ∑ t, wt P l univ (χ t)

theorem mass_pos (l : ℕ) (hl : 0 < l) (hχ : ∃ i, χ i = 0) : 0 < mass χ P l := by
  obtain ⟨t,ht⟩ := hχ
  exact (show 0 < wt P l univ (χ t) by rw [ht]; exact wt_zero _ _ hl _).trans_le
    (single_le_sum (f := fun t => wt P l univ (χ t)) (fun _ _ => wt_nonneg _ _ _ _)
      (mem_univ t))

theorem removed (l : ℕ) (u : Fin d)
    (h : ∀ i ∈ range l, ∀ j ∈ range l,
      0 ≤ coeff χ P l (univ.erase u) (shift 0 (P u) i j)) :
    l * (∑ t, wt P l (univ.erase u) (χ t)) ≤ mass χ P l := by
  rw [mass,← coeff_zero,← coeff_zero]
  conv_rhs => rw [← insert_erase (mem_univ u),coeff_insert χ P _ (notMem_erase u _)]
  rw [← nsmul_eq_mul,← card_range l,← sum_const]
  simp only [card_range]
  apply sum_le_sum
  intro i hi
  have he := single_le_sum (h i hi) hi
  simpa only [shift,sub_self,zero_smul,add_zero] using he

theorem chord_moment (l : ℕ) (u : Fin d)
    (h : ∀ i ∈ range l, ∀ j ∈ range l,
      0 ≤ coeff χ P l (univ.erase u) (shift 0 (P u) i j)) :
    (l:ℝ) * (∑ t, wt P l univ (χ t) * ‖phase (χ t (P u)) - 1‖^2) ≤ 4 * mass χ P l := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (removed χ P l u h) (show (0:ℝ) ≤ 4 by norm_num))
  rw [mul_left_comm (4:ℝ),mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show wt P l univ (χ t) = wt P l (univ.erase u) (χ t) * kernel l (χ t (P u))
      from (prod_erase_mul univ _ (mem_univ u)).symm,mul_assoc,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (kernel_tail l _) (wt_nonneg _ _ _ _)

theorem off_diagonal {P : Fin d → V} {v : V} {i j : ℕ}
    (hi : i < k) (hj : j < k) (hne : i ≠ j)
    (h : IBox b P (shift 0 v i j)) : Resolves P b k v := by
  simp only [shift,zero_add] at h
  rcases lt_or_gt_of_ne hne with ha|ha
  · refine ⟨j-i,by omega,by omega,?_⟩
    obtain ⟨z,hz,he⟩ := h
    refine ⟨fun u => -z u, fun u => by simpa only [Int.natAbs_neg] using hz u,?_⟩
    rw [← natCast_zsmul,show ((j-i:ℕ):ℤ) = -((i:ℤ)-j) by omega,neg_smul,he]
    simp [ev]
  · refine ⟨i-j,by omega,by omega,?_⟩
    rw [← natCast_zsmul, Int.ofNat_sub ha.le]
    exact h

theorem peak_moment (l k : ℕ) (v : V)
    (h : ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j →
      coeff χ P l univ (shift 0 v i j) = 0) :
    (∑ t, wt P l univ (χ t) * kernel k (χ t v)) = k * mass χ P l := by
  have he := expand χ P l univ 0 v k
  simp only [map_zero,phase_zero,Complex.one_re,mul_one] at he
  rw [he,← nsmul_eq_mul,← card_range k,← sum_const]
  simp only [card_range]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi (fun j hj hj' => h i hi j hj hj'.symm)]
  simp [shift,coeff_zero,mass]

#print axioms chord_moment
#print axioms peak_moment

def probes (P : Fin d → V) (R : Finset V) (l k : ℕ) : Finset V :=
  (univ.biUnion fun i => query {0} (P i) l) ∪
    (R.biUnion fun v => query {0} v k)

theorem moments [Module ℚ V] (b k : ℕ) (R : Finset V) :
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → Character V), 0 < mass χ P (2^b) ∧
      (∀ u, ((2^b:ℕ):ℝ) * (∑ t, wt P (2^b) univ (χ t) *
        ‖phase (χ t (P u)) - 1‖^2) ≤ 4 * mass χ P (2^b)) ∧
      ∀ v ∈ R, ¬ Resolves P (b+d) k v →
        (∑ t, wt P (2^b) univ (χ t) * kernel k (χ t v)) = k * mass χ P (2^b) := by
  obtain ⟨T,hT⟩ := spectrum P b univ (probes P R (2^b) k)
  obtain ⟨ι,inst,χ,h0,hχ⟩ := quadrature T
  have hh := hT ι χ hχ
  rw [card_univ,Fintype.card_fin] at hh
  refine ⟨ι,inst,χ,mass_pos χ P _ (by positivity) h0,?_,?_⟩
  · intro u
    apply chord_moment
    intro i hi j hj
    exact (hh _ (subset_univ _) _ (mem_union_left _ (mem_biUnion.mpr
      ⟨u,mem_univ _,mem_query (mem_singleton_self 0) hi hj (P u)⟩))).1
  · intro v hv hn
    apply peak_moment
    intro i hi j hj hne
    by_contra he
    have hm : shift 0 v i j ∈ probes P R (2^b) k := mem_union_right _
      (mem_biUnion.mpr ⟨v,hv,mem_query (mem_singleton_self 0) hi hj v⟩)
    exact hn (off_diagonal (mem_range.mp hi) (mem_range.mp hj) hne
      ((hh _ (subset_univ _) _ hm).2 he))

#print axioms moments
end Cyclic.Denom.Scalar
end
