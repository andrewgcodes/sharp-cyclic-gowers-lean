import OrdersFlagDefs
import OrdersDenomGridFlagPattern
import OrdersDenomGridFlagBlocks

/-! One common polynomial-sized denominator for all roles and all patterns
on the same edge. The second small argument occupies role i, so the
active tuple for a pattern I has exactly 1 + #I arguments, including
the narrow first slot. No lower bound on its radius is required. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Function NearFour NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Denominators
variable {r m : ℕ}

def eval (T : Tensor r m) (i : Fin r) (l : Vec m) (z : Fin r → Vec m) : ℝ :=
  T z l - T (update z i l) (z i)

lemma eval_update (T : Tensor r m) (i : Fin r) (l x : Vec m) (z : Fin r → Vec m) :
    eval T i l (update z i x) = skew T i l x z := by
  simp only [eval,skew,update_idem,update_self]

lemma add_first (T : Tensor r m) (i : Fin r) (a b : Vec m) (z : Fin r → Vec m) :
    eval T i (a+b) z = eval T i a z + eval T i b z := by
  simp only [eval,map_add,MultilinearMap.map_update_add,LinearMap.add_apply]
  ring

lemma add_step (T : Tensor r m) (i : Fin r) (l : Vec m) (z : Fin r → Vec m)
    (j : Fin r) (a b : Vec m) :
    eval T i l (update z j (a+b)) = eval T i l (update z j a) + eval T i l (update z j b) := by
  by_cases hj : j = i
  · subst j
    simp only [eval,update_idem,update_self,map_add,MultilinearMap.map_update_add,
      LinearMap.add_apply]
    ring
  simp only [eval,update_comm hj,update_of_ne (Ne.symm hj),
    MultilinearMap.map_update_add,LinearMap.add_apply]
  ring

variable {p d Q : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {R S ζ : ℝ}

theorem all_patterns (T : Tensor r m) (y : Fin r → Vec m)
    (hQ : 0 < Q) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hR : 0 ≤ R) (hR' : R < 1/2) (hS : 0 ≤ S) (hS' : S < 1/2)
    (h : ∀ i l z, smallActive γ χ R l → smallActive γ χ S (z i) →
      (∀ j, z j = y j ∨ smallActive γ χ S (z j)) → DenomGrid.Near Q ζ (eval T i l z)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^((2^(r+1))*(r*2^r)) ∧
      ∀ i l z, smallActive γ χ (R/Q) l → smallActive γ χ (S/Q) (z i) →
      (∀ j, z j = y j ∨ smallActive γ χ (S/Q) (z j)) →
      ∃ a : ℤ, |(q:ℝ) * eval T i l z - a| ≤ q * ζ := by
  have hp (P : Fin r × Word r) :
      ∃ q : ℕ, 0 < q ∧ q ≤ Q^(2^(r+1)) ∧ (P.1 ∈ P.2 →
        ∀ l z, smallActive γ χ (R/Q) l → (∀ j ∈ P.2, smallActive γ χ (S/Q) (z j)) →
        (∀ j ∉ P.2, z j = y j) → ∃ a : ℤ, |(q:ℝ) * eval T P.1 l z - a| ≤ q * ζ) := by
    by_cases hi : P.1 ∈ P.2
    · have hv : ∀ l z, smallActive γ χ R l → (∀ j ∈ P.2, smallActive γ χ S (z j)) →
          (∀ j ∉ P.2, z j = y j) → DenomGrid.Near Q ζ (eval T P.1 l z) := by
        intro l z hl hv hy
        apply h _ _ _ hl (hv P.1 hi)
        intro j
        by_cases hj : j ∈ P.2
        · exact Or.inr (hv j hj)
        exact Or.inl (hy j hj)
      obtain ⟨q,hq,hb,ht⟩ := pattern P.2 y (eval T P.1) (add_first T P.1)
        (add_step T P.1) hQ hζ hR hR' hS hS' hv
      exact ⟨q,hq,hb,fun _ => ht⟩
    exact ⟨1,one_pos,Nat.one_le_pow _ _ hQ,fun h' => (hi h').elim⟩
  choose q hq hb ht using hp
  have hprod : (∏ P, q P) ≤ Q^((2^(r+1))*(r*2^r)) := by
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun P _ => hb P)).trans ?_
    rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin]
    simp only [Word,Fintype.card_finset,Fintype.card_fin,pow_mul]
    exact le_rfl
  refine ⟨∏ P, q P,prod_pos (fun P _ => hq P),hprod,?_⟩
  intro i l z hl hi hz
  let I : Word r := univ.filter (fun j => smallActive γ χ (S/Q) (z j))
  have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ _,hi⟩
  apply raise_den (dvd_prod_of_mem q (mem_univ (i,I)))
  apply ht (i,I) hiI l z hl
  · exact fun _ hj => (mem_filter.mp hj).2
  intro j hj
  exact (hz j).resolve_right fun hs => hj (mem_filter.mpr ⟨mem_univ _,hs⟩)

end Denominators

theorem skew_uniform {p m d r Q : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {R S ζ : ℝ}
    (T : Tensor r m) (y : Fin r → Vec m)
    (hQ : 0 < Q) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hR : 0 ≤ R) (hR' : R < 1/2) (hS : 0 ≤ S) (hS' : S < 1/2)
    (h : ∀ i l x z, smallActive γ χ R l → smallActive γ χ S x →
      (∀ j, z j = y j ∨ smallActive γ χ S (z j)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |skew T i l x z - a / (q:ℝ)| ≤ ζ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^((2^(r+2))*(r*2^r)) ∧
      ∀ i l x z, smallActive γ χ (R/Q) l → smallActive γ χ (S/Q) x →
      (∀ j, z j = y j ∨ smallActive γ χ (S/Q) (z j)) →
      ∃ a : ℤ, |(q:ℝ) * skew T i l x z - a| ≤ q * ζ := by
  have he : ∀ i l z, smallActive γ χ R l → smallActive γ χ S (z i) →
      (∀ j, z j = y j ∨ smallActive γ χ S (z j)) → DenomGrid.Near Q ζ
        (Denominators.eval T i l z) := by
    intro i l z hl hi hz
    have ht := h i l (z i) z hl hi hz
    rw [← Denominators.eval_update,update_eq_self] at ht
    exact ht
  obtain ⟨q,hq,hb,ht⟩ := Denominators.all_patterns T y hQ hζ hR hR' hS hS' he
  refine ⟨q,hq,hb.trans (Nat.pow_le_pow_right hQ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))),?_⟩
  intro i l x z hl hx hz
  rw [← Denominators.eval_update]
  refine ht i l (update z i x) hl (by rw [update_self]; exact hx) ?_
  intro j
  by_cases hj : j = i
  · subst j; rw [update_self]; exact Or.inr hx
  rw [update_of_ne hj]
  exact hz j

#print axioms Denominators.all_patterns
#print axioms skew_uniform
end Cyclic.Orders.Flag
end
