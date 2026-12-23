import OrdersPartnersCompanionDefs
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open MvPolynomial

/-- The cardinal form of the Schwartz–Zippel bound on a rational grid. -/
theorem grid_zeros {n d : ℕ} (hn : 0 < n) (S : Finset ℚ)
    (p : MvPolynomial (Fin n) ℚ) (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    (Fintype.piFinset (fun _ : Fin n => S) |>.filter fun x => eval x p = 0).card ≤
      d * S.card^(n-1) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simp
  have hs := card_pos.mpr hS
  have hq := (div_le_div_iff₀ (by positivity) (by positivity)).mp
    (schwartz_zippel_totalDegree hp S)
  have hc : (Fintype.piFinset (fun _ : Fin n => S) |>.filter fun x => eval x p = 0).card *
      S.card ≤ p.totalDegree * S.card^n := by exact_mod_cast hq
  refine (Nat.le_of_mul_le_mul_right ?_ hs).trans (Nat.mul_le_mul_right _ hd)
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hn]
  exact hc

namespace Tensor
variable {t m : ℕ}

def select (j : Fin (m^t)) (i : Fin t) : Fin (t*m) :=
  finProdFinEquiv (i,block t m j i)

def form (L : (Fin (m^t) → ℚ) →ₗ[ℚ] ℚ) : MvPolynomial (Fin (t*m)) ℚ :=
  ∑ j : Fin (m^t), C (L (Pi.single j 1)) * ∏ i : Fin t, X (select j i)

lemma degree (L : (Fin (m^t) → ℚ) →ₗ[ℚ] ℚ) : (form L).totalDegree ≤ t := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_finsetProd _ _).trans (by simp)

lemma expand (L : (Fin (m^t) → ℚ) →ₗ[ℚ] ℚ) (x : Fin (t*m) → ℚ) :
    eval x (form L) = L (fun j => ∏ i : Fin t, x (select j i)) := by
  suffices ∀ v : Fin (m^t) → ℚ, ∑ j, L (Pi.single j 1) * v j = L v by
    simp only [form,map_sum,map_mul,eval_C,map_prod,eval_X]
    exact this _
  intro v
  have hv : ∑ j, v j • (Pi.single j 1 : Fin (m^t) → ℚ) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← hv,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma eval_label (L : (Fin (m^t) → ℚ) →ₗ[ℚ] ℚ) (x : Fin (t*m) → ℕ) :
    eval (fun i => (x i:ℚ)) (form L) = L (fun j => (label t m x j:ℚ)) := by
  simp only [expand,label,Int.cast_prod,Int.cast_natCast,select]

/-- This point has a single entry equal to one in each block.
Only the requested monomial survives at this point. -/
def indicator (j : Fin (m^t)) (x : Fin (t*m)) : ℚ :=
  let y := (finProdFinEquiv (m := t) (n := m)).symm x
  if y.2 = block t m j y.1 then 1 else 0

lemma indicator_select (j u : Fin (m^t)) (i : Fin t) :
    indicator j (select u i) = if block t m u i = block t m j i then 1 else 0 := by
  simp only [indicator,select,Equiv.symm_apply_apply]

lemma indicator_product (j : Fin (m^t)) :
    (fun u => ∏ i : Fin t, indicator j (select u i)) = (Pi.single j 1 : Fin (m^t) → ℚ) := by
  funext u
  rw [Pi.single_apply]
  by_cases h : u = j
  · subst u
    simp [indicator_select]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((block t m).injective.ne h)
  exact prod_eq_zero (mem_univ i) ((indicator_select _ _ _).trans (if_neg hi))

theorem nonzero {L : (Fin (m^t) → ℚ) →ₗ[ℚ] ℚ} (hL : L ≠ 0) : form L ≠ 0 := by
  intro hp
  have h (j : Fin (m^t)) : L (Pi.single j 1) = 0 := by
    rw [← indicator_product j,← expand,hp,map_zero]
  apply hL
  ext v
  exact h v

end Tensor
#print axioms grid_zeros
#print axioms Tensor.nonzero

end Cyclic.Orders.Companion
end
