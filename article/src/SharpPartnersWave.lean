import SharpPartnersSquare

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.Sharp.Partners
set_option autoImplicit false
variable {H J ι : Type} [AddCommGroup H] [Fintype H] [Fintype J] [Fintype ι]
  {d n p : ℕ}
  {lab : ι → Z d} {F : ι → H → ℂ} {χ : ι → J → ℂ}

open Gowers (U)

/-- Only fourth order orthogonality on the finite collection of labels
is required. The ambient parameter type J need not agree with H. -/
def Orthogonal (lab : ι → Z d) (χ : ι → J → ℂ) : Prop :=
  ∀ i j k l, (𝔼 w, corner (χ i w) (χ j w) (χ k w) (χ l w)) =
    if balanced lab i j k l then 1 else 0

def wave (F : ι → H → ℂ) (χ : ι → J → ℂ) (v : H) (w : J) (x : H) :=
  ∑ i, F i x * conj (F i (x+v)) * conj (χ i w)

def cross (F : ι → H → ℂ) (v : H) (i j k l : ι) (z : Square H) :=
  face F i j k l z * conj (face F i j k l (translate v z))

omit [Fintype H] [Fintype J] in
lemma expand_wave (F : ι → H → ℂ) (χ : ι → J → ℂ) (v : H) (w : J) (z : Square H) :
    square (wave F χ v w) z =
      ∑ i, ∑ j, ∑ k, ∑ l, cross F v i j k l z *
        conj (corner (χ i w) (χ j w) (χ k w) (χ l w)) := by
  have h₁ : ul (translate v z) = ul z+v := rfl
  have h₂ : ur (translate v z) = ur z+v := by
    change z.1+v+z.2.1 = z.1+z.2.1+v
    abel
  have h₃ : ll (translate v z) = ll z+v := by
    change z.1+v+z.2.2 = z.1+z.2.2+v
    abel
  have h₄ : lr (translate v z) = lr z+v := by
    change z.1+v+z.2.1+z.2.2 = z.1+z.2.1+z.2.2+v
    abel
  unfold square wave
  rw [corner_sum]
  simp only [corner_mul,corner_conj,cross,face,h₁,h₂,h₃,h₄]

def restricted (lab : ι → Z d) (F : ι → H → ℂ) (v : H) (i j k l : ι) :=
  if balanced lab i j k l then 𝔼 z, cross F v i j k l z else 0

lemma U2_wave (ho : Orthogonal lab χ) (F : ι → H → ℂ) (v : H) :
    (↑(𝔼 w, U 2 (wave F χ v w) ^ 4) : ℂ) =
      ∑ i, ∑ j, ∑ k, ∑ l, restricted lab F v i j k l := by
  simp only [Complex.ofReal_expect,U2_formula,expand_wave,expect_sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [expect_comm]
  simp only [← mul_expect,← Gowers.conj_expect,ho i j k l,restricted]
  split <;> simp

omit [Fintype ι] in
lemma norm_restricted (lab : ι → Z d) (F : ι → H → ℂ) (v : H) (i j k l : ι) :
    ‖restricted lab F v i j k l‖ ≤ coupling lab F i j k l := by
  rw [restricted,coupling]
  split
  · exact shifted _ _ _ _ _ _
  · exact norm_zero.le

/-- A lossless comparison between the translated U² energy and the
coefficient coupling. No orthogonal splitting of the group is needed. -/
theorem wave_bound (ho : Orthogonal lab χ) (F : ι → H → ℂ) (v : H) :
    (𝔼 w, U 2 (wave F χ v w) ^ 4) ≤ count lab F := by
  have h₀ : 0 ≤ 𝔼 w, U 2 (wave F χ v w) ^ 4 := expect_nonneg fun _ _ => by positivity
  rw [← abs_of_nonneg h₀,← Real.norm_eq_abs,← Complex.norm_real,U2_wave ho,count]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  exact (norm_sum_le _ _).trans (sum_le_sum fun l _ => norm_restricted _ _ _ _ _ _ _)

#print axioms U2_wave
#print axioms wave_bound

end Cyclic.Sharp.Partners
end
