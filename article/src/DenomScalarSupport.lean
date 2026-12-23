import DenomScalarKernel

/-! Nonnegative Fourier coefficients and short spectral support of the
product of the finite kernels. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


variable (χ : ι → Character V) (P : Fin d → V)

def wt (l : ℕ) (S : Finset (Fin d)) (φ : Character V) : ℝ :=
  ∏ i ∈ S, kernel l (φ (P i))

def coeff (l : ℕ) (S : Finset (Fin d)) (x : V) : ℝ :=
  ∑ t, wt P l S (χ t) * (phase (χ t x)).re

theorem wt_nonneg (l : ℕ) (S : Finset (Fin d)) (φ : Character V) : 0 ≤ wt P l S φ :=
  prod_nonneg fun _ _ => kernel_nonneg _ _

theorem wt_zero (l : ℕ) (hl : 0 < l) (S : Finset (Fin d)) : 0 < wt P l S 0 := by
  simp only [wt,AddMonoidHom.zero_apply,kernel_zero,prod_const]
  positivity

theorem coeff_zero (l : ℕ) (S : Finset (Fin d)) :
    coeff χ P l S 0 = ∑ t, wt P l S (χ t) := by simp [coeff]

def shift (x v : V) (i j : ℕ) : V := x + ((i:ℤ)-j) • v

theorem expand (l : ℕ) (S : Finset (Fin d)) (x v : V) (n : ℕ) :
    (∑ t, wt P l S (χ t) * (kernel n (χ t v) * (phase (χ t x)).re)) =
    ∑ i ∈ range n, ∑ j ∈ range n, coeff χ P l S (shift x v i j) := by
  simp only [kernel_expand,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [coeff,shift,map_add,map_zsmul,zsmul_eq_mul,Int.cast_sub,Int.cast_natCast,sub_mul]

theorem coeff_insert (l : ℕ) {S : Finset (Fin d)} {u : Fin d} (hu : u ∉ S) (x : V) :
    coeff χ P l (insert u S) x =
    ∑ i ∈ range l, ∑ j ∈ range l, coeff χ P l S (shift x (P u) i j) := by
  rw [← expand]
  unfold coeff
  apply sum_congr rfl
  intro t _
  rw [wt,prod_insert hu,wt,mul_comm (kernel _ _),mul_assoc]

theorem shift_box {i j : ℕ} (u : Fin d) (hi : i < 2^b) (hj : j < 2^b) :
    IBox b P (((i:ℤ)-j) • P u) := by
  refine ⟨fun v => if v = u then (i:ℤ)-j else 0,?_,?_⟩
  · intro v
    by_cases hv : v = u
    · simp only [hv,if_true]
      omega
    · simp [hv]
  · simp [ev,ite_smul]

def query (S : Finset V) (v : V) (l : ℕ) : Finset V :=
  S.biUnion (fun x => ((range l) ×ˢ (range l)).image (fun ij => shift x v ij.1 ij.2))

theorem mem_query {S : Finset V} {x : V} (hx : x ∈ S) {i j : ℕ} (hi : i ∈ range l)
    (hj : j ∈ range l) (v : V) : shift x v i j ∈ query S v l :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩

/-- Prepare enough frequencies to control every subproduct and every
query in S. At each step the allowed integer height at most doubles. -/
theorem spectrum (b : ℕ) (J : Finset (Fin d)) (S : Finset V) :
    ∃ T : Finset V, ∀ (ι : Type) [Fintype ι] (χ : ι → Character V),
      Orthogonal χ T → ∀ I ⊆ J, ∀ x ∈ S,
        0 ≤ coeff χ P (2^b) I x ∧
        (coeff χ P (2^b) I x ≠ 0 → IBox (b+J.card) P x) := by
  induction J using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨S,?_⟩
    intro ι inst χ hχ I hi x hx
    by_cases he : x = 0
    · subst x
      rw [coeff_zero]
      exact ⟨sum_nonneg (fun _ _ => wt_nonneg _ _ _ _),fun _ => IBox.zero _ _⟩
    have heI : I = ∅ := subset_empty.mp hi
    have hz := congrArg Complex.re (hχ x hx he)
    rw [Complex.re_sum,Complex.zero_re] at hz
    simp [coeff,heI,wt,hz]
  | @insert u J hu ih =>
    obtain ⟨T,hT⟩ := ih (S ∪ query S (P u) (2^b))
    refine ⟨T,?_⟩
    intro ι inst χ hχ I hi x hx
    rw [card_insert_of_notMem hu, ← add_assoc]
    by_cases he : u ∈ I
    · have hsub : I.erase u ⊆ J := by
        intro v hv
        obtain ⟨hne,hv⟩ := mem_erase.mp hv
        exact (mem_insert.mp (hi hv)).resolve_left hne
      have hs (i) (hi : i ∈ range (2^b)) (j) (hj : j ∈ range (2^b)) :=
        hT ι χ hχ _ hsub _ (mem_union_right S (mem_query hx hi hj (P u)))
      rw [← insert_erase he,coeff_insert χ P _ (notMem_erase _ _)]
      refine ⟨sum_nonneg fun i hi => sum_nonneg fun j hj => (hs i hi j hj).1,?_⟩
      intro hn
      obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero hi'
      have h₁ := (hs i hi j hj).2 hj'
      have h₂ := (shift_box P u (mem_range.mp hi) (mem_range.mp hj)).mono
        (Nat.le_add_right b J.card)
      simpa only [shift,add_sub_cancel_right] using h₁.sub h₂
    · have hsub : I ⊆ J := by
        intro v hv
        exact (mem_insert.mp (hi hv)).resolve_left (by rintro rfl; exact he hv)
      have h := hT ι χ hχ I hsub x (mem_union_left _ hx)
      exact ⟨h.1,fun hn => (h.2 hn).mono (Nat.le_succ _)⟩

#print axioms spectrum

end Cyclic.Denom.Scalar
end
