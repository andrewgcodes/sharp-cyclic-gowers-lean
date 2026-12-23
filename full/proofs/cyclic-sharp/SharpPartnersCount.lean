import SharpPartnersDefs
import SharpNetworkDefs

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.Sharp.Partners
set_option autoImplicit false
variable {H J ι : Type} [AddCommGroup H] [Fintype H] [Fintype J] [Fintype ι]
  {d n p : ℕ}
  {lab : ι → Z d} {F : ι → H → ℂ} {χ : ι → J → ℂ}

/-- The normalized square average, using a uniform base point and steps. -/
abbrev Square (H : Type) := H × H × H

def ul (z : Square H) := z.1
def ur (z : Square H) := z.1 + z.2.1
def ll (z : Square H) := z.1 + z.2.2
def lr (z : Square H) := z.1 + z.2.1 + z.2.2

def balanced (lab : ι → Z d) (i j k l : ι) :=
  lab i - lab j - lab k + lab l = 0

def prob (F : ι → H → ℂ) (i : ι) (x : H) := ‖F i x‖^2
def weight (F : ι → H → ℂ) (i : ι) := 𝔼 x, prob F i x

def score (F : ι → H → ℂ) (i j k l : ι) (z : Square H) :=
  prob F i (ul z) * prob F j (ur z) * prob F k (ll z) * prob F l (lr z)

def coupling (lab : ι → Z d) (F : ι → H → ℂ) (i j k l : ι) : ℝ :=
  if balanced lab i j k l then 𝔼 z, score F i j k l z else 0

def count (lab : ι → Z d) (F : ι → H → ℂ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, coupling lab F i j k l

def Bessel (F : ι → H → ℂ) : Prop := ∀ x, (∑ i, prob F i x) ≤ 1

omit [AddCommGroup H] [Fintype H] [Fintype ι] in
lemma prob_nn (F : ι → H → ℂ) (i : ι) (x : H) : 0 ≤ prob F i x := sq_nonneg _

omit [AddCommGroup H] [Fintype H] in
lemma Bessel.one (h : Bessel F) (i : ι) (x : H) : prob F i x ≤ 1 :=
  (single_le_sum (f := fun j => prob F j x) (fun _ _ => prob_nn _ _ _) (mem_univ i)).trans (h x)

omit [Fintype H] [Fintype ι] in
lemma score_nn (F : ι → H → ℂ) (i j k l : ι) (z : Square H) : 0 ≤ score F i j k l z :=
  mul_nonneg (mul_nonneg (mul_nonneg (prob_nn _ _ _) (prob_nn _ _ _))
    (prob_nn _ _ _)) (prob_nn _ _ _)

omit [AddCommGroup H] [Fintype ι] in
lemma weight_nn (F : ι → H → ℂ) (i : ι) : 0 ≤ weight F i :=
  expect_nonneg fun _ _ => prob_nn _ _ _

lemma Bessel.total (h : Bessel F) : (∑ i, weight F i) ≤ 1 := by
  simp only [weight,← expect_sum_comm]
  exact expect_le univ_nonempty (fun x _ => h x)

omit [Fintype ι] in
lemma coupling_nn (lab : ι → Z d) (F : ι → H → ℂ) (i j k l : ι) :
    0 ≤ coupling lab F i j k l := by
  rw [coupling]
  split
  · exact expect_nonneg fun _ _ => score_nn _ _ _ _ _ _
  · exact le_rfl

omit [Fintype ι] in
lemma coupling_support (i j k l : ι) (h : 0 < coupling lab F i j k l) :
    lab i - lab j - lab k + lab l = 0 :=
  by_contra fun hn => (lt_irrefl (0:ℝ)) (by simpa only [coupling,if_neg (show
    ¬ balanced lab i j k l from hn)] using h)

omit [Fintype ι] in
lemma coupling_le (lab : ι → Z d) (F : ι → H → ℂ) (i j k l : ι) :
    coupling lab F i j k l ≤ 𝔼 z, score F i j k l z := by
  unfold coupling
  split
  · exact le_rfl
  · exact expect_nonneg fun _ _ => score_nn _ _ _ _ _ _

omit [AddCommGroup H] [Fintype ι] in
lemma independent (e : Square H ≃ Square H) (F : ι → H → ℂ) (i j k : ι) :
    (𝔼 z, prob F i (e z).1 * prob F j (e z).2.1 * prob F k (e z).2.2) =
      weight F i * weight F j * weight F k := by
  have h := Fintype.expect_equiv e _
    (fun w => prob F i w.1 * prob F j w.2.1 * prob F k w.2.2) (fun _ => rfl)
  rw [h]
  simp only [← univ_product_univ,expect_product,← mul_expect,← expect_mul,weight]

def omit₁ (H : Type) [AddCommGroup H] : Square H ≃ Square H where
  toFun z := (ur z,ll z,lr z)
  invFun y := (y.1+y.2.1-y.2.2, y.2.2-y.2.1, y.2.2-y.1)
  left_inv := by rintro ⟨x,h,k⟩; simp only [ur,ll,lr,Prod.mk.injEq]; constructor
                 · abel
                 · constructor <;> abel
  right_inv := by rintro ⟨x,h,k⟩; simp only [ur,ll,lr,Prod.mk.injEq]; constructor
                  · abel
                  · constructor <;> abel

def omit₂ (H : Type) [AddCommGroup H] : Square H ≃ Square H where
  toFun z := (ul z,ll z,lr z)
  invFun y := (y.1,y.2.2-y.2.1,y.2.1-y.1)
  left_inv := by rintro ⟨x,h,k⟩; simp only [ul,ll,lr,Prod.mk.injEq]; exact ⟨trivial,by abel,by abel⟩
  right_inv := by rintro ⟨x,h,k⟩; simp only [ul,ll,lr,Prod.mk.injEq]; exact ⟨trivial,by abel,by abel⟩

def omit₃ (H : Type) [AddCommGroup H] : Square H ≃ Square H where
  toFun z := (ul z,ur z,lr z)
  invFun y := (y.1,y.2.1-y.1,y.2.2-y.2.1)
  left_inv := by rintro ⟨x,h,k⟩; simp only [ul,ur,lr,Prod.mk.injEq]; exact ⟨trivial,by abel,by abel⟩
  right_inv := by rintro ⟨x,h,k⟩; simp only [ul,ur,lr,Prod.mk.injEq]; exact ⟨trivial,by abel,by abel⟩

def omit₄ (H : Type) [AddCommGroup H] : Square H ≃ Square H where
  toFun z := (ul z,ur z,ll z)
  invFun y := (y.1,y.2.1-y.1,y.2.2-y.1)
  left_inv := by rintro ⟨x,h,k⟩; simp only [ul,ur,ll,Prod.mk.injEq]; exact ⟨trivial,by abel,by abel⟩
  right_inv := by rintro ⟨x,h,k⟩; simp only [ul,ur,ll,Prod.mk.injEq]; exact ⟨trivial,by abel,by abel⟩

#print axioms independent


lemma bound₁ (h : Bessel F) (lab : ι → Z d) (i j k l : ι) :
    coupling lab F i j k l ≤ weight F j * weight F k * weight F l := by
  apply (coupling_le _ _ _ _ _ _).trans
  rw [← independent (omit₁ H)]
  apply expect_le_expect
  intro z _
  have h₀ := mul_le_of_le_one_left (prob_nn F j (ur z)) (h.one i (ul z))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (prob_nn F k (ll z)))
    (prob_nn F l (lr z))

lemma bound₂ (h : Bessel F) (lab : ι → Z d) (i j k l : ι) :
    coupling lab F i j k l ≤ weight F i * weight F k * weight F l := by
  apply (coupling_le _ _ _ _ _ _).trans
  rw [← independent (omit₂ H)]
  apply expect_le_expect
  intro z _
  have h₀ := mul_le_of_le_one_right (prob_nn F i (ul z)) (h.one j (ur z))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (prob_nn F k (ll z)))
    (prob_nn F l (lr z))

lemma bound₃ (h : Bessel F) (lab : ι → Z d) (i j k l : ι) :
    coupling lab F i j k l ≤ weight F i * weight F j * weight F l := by
  apply (coupling_le _ _ _ _ _ _).trans
  rw [← independent (omit₃ H)]
  apply expect_le_expect
  intro z _
  have h₀ := mul_le_of_le_one_right
    (mul_nonneg (prob_nn F i (ul z)) (prob_nn F j (ur z))) (h.one k (ll z))
  exact mul_le_mul_of_nonneg_right h₀ (prob_nn F l (lr z))

lemma bound₄ (h : Bessel F) (lab : ι → Z d) (i j k l : ι) :
    coupling lab F i j k l ≤ weight F i * weight F j * weight F k := by
  apply (coupling_le _ _ _ _ _ _).trans
  rw [← independent (omit₄ H)]
  apply expect_le_expect
  intro z _
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (prob_nn F i (ul z))
    (prob_nn F j (ur z))) (prob_nn F k (ll z))) (h.one l (lr z))

/-- Pass a square count of squared partial Fourier coefficients to the
weighted inverse theorem. No dimension enters this step. -/
theorem extract (h : Weighted) :
    ∃ C : ℕ, ∀ {H ι : Type} [AddCommGroup H] [Fintype H] [Fintype ι] {n d : ℕ},
      2 ≤ n → ∀ (lab : ι → Z d) (F : ι → H → ℂ),
      Function.Injective lab → Bessel F → eps n ≤ count lab F →
      ∃ W : Finset (Z d), rank W ≤ C*n ∧
        eps (C*n) ≤ ∑ i, if lab i ∈ W then weight F i else 0 := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro H ι _ _ _ n d hn lab F hi hf he
  obtain ⟨W,_,hr,hm⟩ := hC hn lab (weight F) (coupling lab F) hi (weight_nn F) hf.total
    (coupling_nn lab F) coupling_support he
    (bound₁ hf lab) (bound₂ hf lab) (bound₃ hf lab) (bound₄ hf lab)
  exact ⟨W,hr,hm⟩

#print axioms extract

end Cyclic.Sharp.Partners
end
