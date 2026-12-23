import OrdersPartnersVariableRows

noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Coefficients Denom.Exact Propagate
open Cube (pr values)
open Moments (sign diff face)
variable {H : Type} [AddCommGroup H] {k j L M N d a b : ℕ}
    {P : Fin d → H → ℝ} {S A : Finset (H → ℝ)} {c : Params k H}

def collect (k : ℕ) (A : Finset (H → ℝ)) :=
  univ.image (fun r : Word k → ↥A => ∑ u, sign u • (r u).val)

lemma Catalog.collect (h : Catalog j L A) (k : ℕ) : Catalog j (2^k*L) (collect k A) := by
  constructor
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,word_card,mul_comm (2^k),pow_mul]
    exact Nat.pow_le_pow_left h.1 _
  intro f hf
  obtain ⟨r,_,rfl⟩ := mem_image.mp hf
  rw [← word_card k]
  exact NP.sum_fun (fun i => (h.2 _ (r i).property).zsmul _)

lemma sum_row_bound {z : Word k → ℤ} (hz : ∀ u, |z u| ≤ (2:ℤ)^L) :
    |∑ u, sign u * z u| ≤ (2:ℤ)^(k+L) := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => (2:ℤ)^L) (fun u _ => (abs_sign_mul u _).le.trans (hz u))).trans ?_
  rw [sum_const,card_univ,word_card,nsmul_eq_mul,pow_add]
  push_cast
  exact le_rfl

lemma combine {v : Word k → ℝ} (h : ∀ u, Row L P A c (v u)) :
    Row (k+L) P (collect k A) c (∑ u, sign u • v u) := by
  unfold Row at h
  choose z f hz hf he using h
  let y := fun w i => ∑ u, sign u * z u w i
  let g := fun w => ∑ u, sign u • f u w
  refine ⟨y,g,fun w i => sum_row_bound (fun u => hz u w i),?_,?_⟩
  · intro w
    exact mem_image.mpr ⟨fun u => ⟨f u w,hf u w⟩, mem_univ _,rfl⟩
  simp only [he,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [smul_add,sum_add_distrib,g,Finset.sum_apply,Pi.smul_apply]
  congr 1
  simp only [mul_sum,y,Int.cast_sum,sum_mul,Int.cast_mul,zsmul_eq_mul (α := ℝ),mul_assoc]
  rw [sum_comm]

lemma Row.increase {v : ℝ} (h : Row L P A c v) (hl : L ≤ M) :
    Row M P A c v := by
  obtain ⟨z,f,hz,hf,he⟩ := h
  exact ⟨z,f,fun w i => (hz w i).trans (pow_le_pow_right₀ (by norm_num) hl),hf,he⟩

#print axioms combine

end Cyclic.Orders.Agreement.Variable
end
