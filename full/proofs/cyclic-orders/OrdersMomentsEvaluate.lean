import OrdersMomentsArray

/-! The vertex coefficients really expand the vertex power polynomial,
over any commutative ring. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k e : ℕ} {A R : Type} [AddCommGroup A] [CommRing R]

def monomial (e : ℕ) (c : Params k R) (α : Multi k) : R :=
  c.2 ^ (e-degree α) * ∏ i, c.1 i ^ α i

def evaluate (e : ℕ) (c : Params k R) (a : Multi k → R) :=
  ∑ q ∈ range (e+1), ∑ α ∈ piAntidiag univ q, a α * monomial e c α

lemma masked_product (t : Word k) (h : Steps k R) (α : Multi k) :
    (∏ j, (mask t h j)^α j) = if supp α ⊆ t then ∏ j, h j ^ α j else 0 := by
  split
  next hsub =>
    apply prod_congr rfl
    intro j _
    by_cases hj : j ∈ t
    · simp [mask,hj]
    have hz : α j = 0 := Nat.eq_zero_of_not_pos (fun he =>
      hj (hsub (mem_filter.mpr ⟨mem_univ _,he⟩)))
    simp [hz]
  next hn =>
    obtain ⟨i,hi,hni⟩ := not_subset.mp hn
    exact prod_eq_zero (mem_univ i) (by
      rw [mask,if_neg hni,zero_pow (Nat.ne_of_gt (mem_filter.mp hi).2)])

lemma vertex_eval (e : ℕ) (c : Params k R) (t : Word k) :
    slot t c ^ e = evaluate e c (fun α => (vertexCoeff e t α : R)) := by
  have he : slot t c = (∑ i, mask t c.1 i) + c.2 := by
    simp [slot_eq,mask,sum_ite_mem,add_comm]
  rw [he,add_pow,evaluate]
  apply sum_congr rfl
  intro q _
  rw [sum_pow_eq_sum_piAntidiag,sum_mul,sum_mul]
  apply sum_congr rfl
  intro α hα
  have hd : degree α = q := (mem_piAntidiag.mp hα).1
  rw [masked_product,monomial,vertexCoeff]
  by_cases hs : supp α ⊆ t
  · rw [if_pos hs,if_pos hs,multi,hd,Nat.cast_mul]
    ring
  · rw [if_neg hs,if_neg hs]
    simp

theorem Represents.eval {a : Multi k → A} {w : Word k → A} (hw : Represents e a w)
    (L : A →+ R) (c : Params k R) :
    (e.factorial : R) * evaluate e c (fun α => L (a α)) =
      ∑ t, L (w t) * slot t c ^ e := by
  simp only [vertex_eval,evaluate,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro α hα
  have hd : degree α = q := (mem_piAntidiag.mp hα).1
  have he := congrArg L (hw α (hd.le.trans (Nat.le_of_lt_succ (mem_range.mp hq))))
  simp only [map_nsmul,map_sum,nsmul_eq_mul] at he
  rw [← mul_assoc,he,sum_mul]
  apply sum_congr rfl
  intro t _
  ring

#print axioms Represents.eval
end Cyclic.Orders.Moments
end
