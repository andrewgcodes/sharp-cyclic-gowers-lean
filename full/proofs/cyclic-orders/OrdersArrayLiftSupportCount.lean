import OrdersArrayLiftReadSite

/-! Use the multiset of variables with repetitions to
encode a monomial of degree at most k. This bound also
covers constant terms and an empty set of variables. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {P : MvPolynomial (Fin m) ℝ} {K : ℝ} {z : Sample m}


abbrev Monomials (m k : ℕ) := Σ j : Fin (k+1), Sym (Fin m) j.val

lemma monomials_card (m k : ℕ) :
    Fintype.card (Monomials m k) ≤ (k+1)*(m+k)^k := by
  simp only [Monomials,Fintype.card_sigma,Sym.card_sym_eq_choose,Fintype.card_fin]
  have h (j : Fin (k+1)) : (m+j.val-1).choose j.val ≤ (m+k)^k := by
    simpa only [one_pow,mul_one] using
      degree_bound (n:=1) (A:=m) (m:=m) le_rfl (by simp) (Nat.le_of_lt_succ j.isLt)
  refine (sum_le_sum (s:=univ) (fun j _ => h j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem support_card (hp : P.totalDegree ≤ k) : P.support.card ≤ (k+1)*(m+k)^k := by
  let f : ↥P.support → Monomials m k := fun a =>
    ⟨⟨degree a.val,Nat.lt_succ_of_le ((le_totalDegree a.property).trans hp)⟩,
      Sym.mk a.val.toMultiset (exponent_size _)⟩
  let g : Monomials m k → Exponent m := fun a => Multiset.toFinsupp (a.2 : Multiset (Fin m))
  have he (a : ↥P.support) : g (f a) = a.val := Finsupp.toMultiset_toFinsupp _
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← he a,← he b,hab]
  simpa only [Fintype.card_coe] using
    (Fintype.card_le_of_injective f hi).trans (monomials_card m k)

#print axioms monomials_card
#print axioms support_card

end Cyclic.Orders.Joint.ArrayLift
end
