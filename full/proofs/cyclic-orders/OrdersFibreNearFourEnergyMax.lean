import OrdersFibreNearFourEnergyQuad

/-! Maximize a rational power of energy density. The chosen exponent
8/3 gives a quadratic recurrence for successive tail sizes. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Energy
open Cube (len len_pos len_nonneg len_mono)
open Fourier (power signal)
variable {G : Type} [AddCommGroup G] [Fintype G]
  {A B C D S T X Y : Finset (Fourier.Char G)}


structure Optimal (A : Finset (Fourier.Char G)) : Prop where
  nonempty : A.Nonempty
  best : ∀ X ⊆ A, E X ^ 3 * len A ^ 8 ≤ E A ^ 3 * len X ^ 8

theorem maximize (hS : S.Nonempty) :
    ∃ A ⊆ S, Optimal A ∧ len S ^ 4 ≤ len (S+S)^3 * len A := by
  let F := fun A : Finset (Fourier.Char G) => E A ^ 3 / len A ^ 8
  let R := S.powerset.filter (fun s => s.Nonempty)
  have hs : S ∈ R := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hS⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image R F (show R.Nonempty from ⟨_,hs⟩)
  obtain ⟨ha,ha'⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp ha
  have hpos := len_pos ha'
  have he (X) (hx : X ⊆ S) :
      E X ^ 3 * len A ^ 8 ≤ E A ^ 3 * len X ^ 8 := by
    rcases X.eq_empty_or_nonempty with h|h
    · subst X; simp [E,quad,len]
    have hh := len_pos h
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mp
      (hm X (mem_filter.mpr ⟨mem_powerset.mpr hx,h⟩))
  refine ⟨A,hsub,⟨ha',fun X h => he X (h.trans hsub)⟩,?_⟩
  have hs' := len_pos hS
  have hw : E S ^ 3 * len A ^ 8 ≤ (len A^3)^3 * len S ^ 8 :=
    (he S Subset.rfl).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (nn _ _ _ _) (upper A) 3) (by positivity))
  have hss := len_nonneg (S+S)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < len S ^ 8 * len A ^ 8)
  calc
    _ = (len S ^ 4)^3 * len A ^ 8 := by ring
    _ ≤ (len (S+S)*E S)^3 * len A ^ 8 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (lower S) 3) (by positivity)
    _ = len (S+S)^3 * (E S ^ 3 * len A ^ 8) := by ring
    _ ≤ len (S+S)^3 * ((len A^3)^3 * len S^8) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

section
omit [Fintype G]

lemma mono₂ (h : B ⊆ Y) (A C D : Finset (Fourier.Char G)) :
    quad A B C D ≤ quad A Y C D := by rw [first,first A Y]; exact mono h _ _ _

lemma mono₃ (h : C ⊆ X) (A B D : Finset (Fourier.Char G)) :
    quad A B C D ≤ quad A B X D := by rw [swap,swap A B X]; exact mono h _ _ _

lemma mono₄ (h : D ⊆ X) (A B C : Finset (Fourier.Char G)) :
    quad A B C D ≤ quad A B C X := by rw [last,last A B C X]; exact mono₃ h _ _ _

lemma remove_three (hY : Y ⊆ A) (X : Finset (Fourier.Char G)) :
    quad X A A A - quad X (A \ Y) (A \ Y) (A \ Y) ≤
      quad X Y A A + 2*quad X A Y A := by
  let R := A \ Y
  have hr : R ⊆ A := sdiff_subset
  have h₁ : quad X A A A - quad X R A A = quad X Y A A := by
    rw [first,first X R,first X Y]; exact sub_first hY _ _ _
  have h₂ : quad X R A A - quad X R R A ≤ quad X A Y A := by
    rw [swap,swap X R R A,sub_first hY,swap]
    exact mono₂ hr _ _ _
  have h₃ : quad X R R A - quad X R R R ≤ quad X A Y A := by
    rw [last,swap,swap X R R R,sub_first hY,swap]
    exact (mono₂ hr _ _ _).trans (mono₄ hr _ _ _)
  change quad X A A A - quad X R R R ≤ _
  linarith only [h₁,h₂,h₃]

lemma remove_all (hX : X ⊆ A) : E A - E (A \ X) ≤ 4 * quad X A A A := by
  have h := remove_three hX (A \ X)
  have h₁ : quad (A \ X) X A A ≤ quad X A A A := by
    rw [first]; exact mono₂ sdiff_subset _ _ _
  have h₂ : quad (A \ X) A X A ≤ quad X A A A := by
    rw [swap]; exact mono₃ sdiff_subset _ _ _
  unfold E
  linarith only [h,h₁,h₂,sub_first hX A A A]

lemma Optimal.sub_bound (hA : Optimal A) (hX : X ⊆ A) :
    E X * len A ≤ E A * len X := by
  have ha := len_pos hA.nonempty
  have hx := len_nonneg X
  have hpos : 0 ≤ E A := nn _ _ _ _
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < len A^5)
  calc
    _ = E X^3 * len A^8 := by ring
    _ ≤ E A^3 * len X^8 := hA.best X hX
    _ = (E A * len X)^3 * len X^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (len_mono hX) 5) (by positivity)

lemma Optimal.density (hA : Optimal A) (hX : X ⊆ A) :
    E A * len X ≤ 4 * quad X A A A * len A := by
  have hs : len (A \ X) + len X = len A := by
    rw [len,len,len,← Nat.cast_add,card_sdiff_add_card_eq_card hX]
  have he := hA.sub_bound (show A \ X ⊆ A from sdiff_subset)
  rw [show len (A \ X) = len A - len X by linarith only [hs]] at he
  linarith only [he,mul_le_mul_of_nonneg_right (remove_all hX) (len_nonneg A)]

end

lemma mixed_tail (hY : Y ⊆ A) (h : quad X (A \ Y) (A \ Y) (A \ Y) = 0) :
    quad X A A A ^ 4 ≤ 3^4 * (E X * E Y * (E A * E A)) := by
  have hu := remove_three hY X
  rw [h,sub_zero] at hu
  have hh : ∃ q, 0 ≤ q ∧ quad X A A A ≤ 3*q ∧ q^4 ≤ E X * E Y * (E A * E A) := by
    rcases le_total (quad X A Y A) (quad X Y A A) with h₁|h₁
    · exact ⟨_,nn _ _ _ _,by linarith only [hu,h₁],mixed X Y A A⟩
    · refine ⟨quad X A Y A,nn _ _ _ _,by linarith only [hu,h₁],?_⟩
      exact (mixed X A Y A).trans_eq (by ring)
  obtain ⟨q,_,hq,he⟩ := hh
  apply (pow_le_pow_left₀ (nn _ _ _ _) hq 4).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

#print axioms maximize
#print axioms Optimal.density
#print axioms mixed_tail
end Energy
end Cyclic.Orders.NearFour
end
