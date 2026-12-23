import OrdersMomentsVariables

/-! Counting the occurrences of each variable identifies the ordered
symbol with ordinary monomials without introducing a denominator. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Index Multi multiplicity degree)
variable {e k : ℕ} {i : Fin k} {I : Type} [Fintype I] [DecidableEq I]

def mon (e : ℕ) (p : Var k → ℤ) (α : Multi k) :=
  p none ^ (e - degree α) * ∏ j, p (some j) ^ α j

def counts (t : Fin e → Var k) : Multi k := fun j => multiplicity t (some j)

omit [Fintype I] in
lemma count_fiber (t : Fin e → I) (j : I) :
    multiplicity t j = (univ.filter (fun a => t a = j)).card := by
  unfold Moments.multiplicity Moments.Fibre
  let d : DecidablePred (fun a => t a = j) := fun a => Classical.propDecidable _
  rw [@Fintype.card_subtype _ _ (fun a => t a = j) (@Subtype.fintype _ _ d _) d]
  congr 1
  ext a; simp

lemma symbol_prod (p : I → ℤ) (t : Fin e → I) :
    symbol p t = ∏ j, p j ^ multiplicity t j := by
  have he (j : I) : multiplicity t j = (univ.filter (fun a => t a = j)).card :=
    count_fiber t j
  simpa only [prod_const,he,symbol,tensor] using (prod_fiberwise' univ t p).symm

lemma counts_total (t : Fin e → Var k) : multiplicity t none + degree (counts t) = e := by
  have h : (∑ j, multiplicity t j) = e := by
    have he (j) : multiplicity t j = (univ.filter (fun a => t a = j)).card :=
      count_fiber t j
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin,he]
      using sum_fiberwise' univ t (fun _ => (1:ℕ))
  rw [Fintype.sum_option] at h
  exact h

lemma counts_le (t : Fin e → Var k) : degree (counts t) ≤ e := by
  have := counts_total t
  omega

lemma symbol_mon (p : Var k → ℤ) (t : Fin e → Var k) :
    symbol p t = mon e p (counts t) := by
  have hh : e - degree (counts t) = multiplicity t none := by have := counts_total t;omega
  rw [symbol_prod,Fintype.prod_option,mon,hh]
  rfl

lemma mon_word {α : Multi k} (h : degree α ≤ e) :
    ∃ t : Fin e → Var k, counts t = α := by
  let f := fun j : Var k => j.elim (e-degree α) α
  have hf : ∑ j, f j = e := by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel h
  obtain ⟨t,ht⟩ := Moments.exists_word f hf
  exact ⟨t,funext fun i => congrFun ht (some i)⟩

lemma split_symbol (z : Index e i) (p : Var k → ℤ) (a : ℤ) :
    symbol (casesLin p a) z.word =
      p none ^ (e - degree z.α) *
        (a ^ z.b * ((∏ j ∈ univ.erase i, p (some j) ^ z.α j) *
          p (some i) ^ (z.α i - z.b))) := by
  rw [symbol_prod,z.word_profile,Fintype.prod_option,Fintype.prod_option]
  change p none ^ _ * (a ^ _ * ∏ j, p (some j) ^
    Function.update z.α i (z.α i-z.b) j) = _
  rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 3
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma parent_symbol (z : Index e i) (p : Var k → ℤ) :
    symbol (parentLin i p) z.word = mon e p z.α := by
  rw [parentLin,split_symbol,mon,← prod_erase_mul _ (fun j => p (some j)^z.α j)
    (mem_univ i),mul_left_comm (p (some i)^z.b),← pow_add,Nat.add_sub_of_le z.hb]

lemma first_symbol (z : Index e i) (p : Var k → ℤ) :
    symbol (firstLin p) z.word = if z.b = 0 then mon e p z.α else 0 := by
  rw [firstLin,split_symbol]
  by_cases he : z.b = 0
  · rw [if_pos he,he,pow_zero,one_mul,Nat.sub_zero,prod_erase_mul _ _ (mem_univ i)]
    rfl
  · rw [if_neg he,zero_pow he,zero_mul,mul_zero]

lemma second_symbol (z : Index e i) (p : Var k → ℤ) :
    symbol (secondLin i p) z.word = mon e p (Function.update z.α i z.b) := by
  have hd := Moments.degree_update z.α i z.b
  have hh : e - degree (Function.update z.α i z.b) =
      e - degree z.α + (z.α i - z.b) := by have := z.hα; have := z.hb; omega
  have hu : (∏ j ∈ univ.erase i, Function.update p (some i) (p none) (some j) ^ z.α j) =
      ∏ j ∈ univ.erase i, p (some j) ^ Function.update z.α i z.b j := by
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [secondLin,split_symbol,mon,hh,pow_add,hu,← prod_erase_mul univ
    (fun j => p (some j) ^ Function.update z.α i z.b j) (mem_univ i)]
  simp only [Function.update_of_ne (show (none : Var k) ≠ some i from by simp),
    Function.update_self]
  ring

end Reduce
#print axioms Reduce.parent_symbol
#print axioms Reduce.second_symbol
end Cyclic.Orders.Agreement
end
