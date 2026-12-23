import OrdersNearFourDefs
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Polarization with the forward-difference sign. A term missing
one edge cancels between the two halves of the Boolean cube. With
as many slots as edges, the remaining substitutions are permutations. -/
noncomputable section
namespace Cyclic.Orders.Flag.Primitive
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

abbrev Form (r : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] :=
  MultilinearMap ℝ (fun _ : Fin r => E) ℝ

def sign (w : Word r) : ℝ := (-1:ℝ)^(r-w.card)

lemma sign_insert {w : Word r} {i : Fin r} (hi : i ∉ w) : sign (insert i w) = -sign w := by
  have hc := card_le_univ (insert i w)
  rw [card_insert_of_notMem hi,Fintype.card_fin] at hc
  rw [sign,sign,card_insert_of_notMem hi]
  have he : r-w.card = r-(w.card+1)+1 := by omega
  rw [he,pow_succ,mul_neg_one,neg_neg]

lemma unused (v : Word r → ℝ) (i : Fin r) (h : ∀ w, v (insert i w) = v w) :
    ∑ w : Word r, sign w * v w = 0 := by
  rw [← powerset_univ,← insert_erase (mem_univ i),sum_powerset_insert (notMem_erase _ _)]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro w hw
  have hi : i ∉ w := fun hi => (notMem_erase _ _) (mem_powerset.mp hw hi)
  rw [h,sign_insert hi,neg_mul,add_neg_cancel]

def part (h : Fin r → E) (σ : Fin r → Fin r) (w : Word r) (i : Fin r) :=
  if σ i ∈ w then h (σ i) else 0

lemma part_sum (P : Form r E) (h : Fin r → E) (σ : Fin r → Fin r) :
    (∑ w : Word r, sign w * P (part h σ w)) =
      if Function.Bijective σ then P (h ∘ σ) else 0 := by
  by_cases he : Function.Bijective σ
  · rw [if_pos he,sum_eq_single_of_mem univ (mem_univ _)]
    · have hpart : part h σ univ = h ∘ σ := by funext j; simp [part]
      simp [sign,hpart]
    intro w _ hw
    obtain ⟨j,_,hj⟩ := not_subset.mp (show ¬univ ⊆ w from
      fun h' => hw (Subset.antisymm (subset_univ _) h'))
    obtain ⟨i,rfl⟩ := he.2 j
    rw [P.map_coord_zero i (by simp [part,hj]),mul_zero]
  have hs : ¬Function.Surjective σ := fun hh => he ⟨Finite.injective_iff_surjective.mpr hh,hh⟩
  obtain ⟨i,hi⟩ := not_forall.mp hs
  push Not at hi
  rw [if_neg he]
  apply unused _ i
  intro w
  have hp : part h σ (insert i w) = part h σ w := by funext j; simp [part,hi j]
  rw [hp]

theorem polarize (P : Form r E) (h : Fin r → E) :
    (∑ w : Word r, sign w * P (fun _ => ∑ i ∈ w, h i)) =
      ∑ σ : Equiv.Perm (Fin r), P (h ∘ σ) := by
  have hd (w : Word r) : P (fun _ => ∑ i ∈ w, h i) =
      ∑ σ : Fin r → Fin r, P (part h σ w) := by
    have he := P.map_sum (α := fun _ => Fin r) (fun _ j => if j ∈ w then h j else 0)
    simpa only [← sum_filter,filter_mem_eq_inter,univ_inter] using! he
  simp only [hd,mul_sum]
  rw [sum_comm]
  simp only [part_sum,← sum_filter]
  symm
  refine sum_bij (fun σ _ => (σ : Fin r → Fin r)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun σ _ => mem_filter.mpr ⟨mem_univ _,σ.bijective⟩
  · intro a _ b _ hab
    exact Equiv.ext (congrFun hab)
  · intro f hf
    exact ⟨Equiv.ofBijective f (mem_filter.mp hf).2,mem_univ _,rfl⟩

#print axioms polarize
end Cyclic.Orders.Flag.Primitive
end
