import OrdersMomentsFibres
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Mixed differences with e separate increments in prescribed argument
slots. No characteristic assumption or division in the target. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {e : ℕ} {I H A D : Type} [AddCommGroup H] [AddCommGroup A]

def inputs (x : Fin e → I) (h : Fin e → H) (u : Word e) (i : I) :=
  ∑ j, if j ∈ u ∧ x j = i then h j else 0

def term (x y : Fin e → I) (h : Fin e → H) (r : Fin e → Fin e) (u : Word e) (j : Fin e) :=
  if r j ∈ u ∧ x (r j) = y j then h (r j) else 0

lemma signed_sum (s : Word e) [Fintype D] (g : Word e → D → A) :
    signed s (fun u => ∑ j, g u j) = ∑ j, signed s (fun u => g u j) := by
  simp only [signed,smul_sum]
  rw [sum_comm]

lemma signed_unused {g : Word e → A} (i : Fin e)
    (h : ∀ t, g (insert i t) = g t) : signed univ g = 0 := by
  rw [← insert_erase (mem_univ i),signed_insert (notMem_erase _ _)]
  simp only [h,sub_self]

abbrev MultiAdd (e : ℕ) (H A : Type) [AddCommGroup H] [AddCommGroup A] :=
  MultilinearMap ℤ (fun _ : Fin e => H) A

def Symmetric (B : MultiAdd e H A) :=
  ∀ (h : Fin e → H) (r : Fin e → Fin e), Function.Bijective r → B (h ∘ r) = B h

lemma term_sum_raw (B : (Fin e → H) → A)
    (hB : ∀ h : Fin e → H, ∀ r : Fin e → Fin e, Function.Bijective r → B (h ∘ r) = B h)
    (hz : ∀ m : Fin e → H, ∀ i, m i = 0 → B m = 0) (x y : Fin e → I)
    (h : Fin e → H) (r : Fin e → Fin e) :
    signed univ (fun u => B (term x y h r u)) =
      if Function.Bijective r ∧ ∀ i, x (r i) = y i then ((-1:ℤ)^e) • B h else 0 := by
  by_cases hr : Function.Bijective r
  · by_cases he : ∀ i, x (r i) = y i
    · rw [if_pos ⟨hr,he⟩,signed,powerset_univ,sum_eq_single_of_mem univ (mem_univ _)]
      · have hg : term x y h r univ = h ∘ r := by ext; simp [term,he]
        rw [hg,hB h r hr,card_univ,Fintype.card_fin]
      · intro t _ ht
        obtain ⟨i,_,hi⟩ := not_subset.mp (show ¬univ ⊆ t from
          fun hc => ht (Subset.antisymm (subset_univ _) hc))
        obtain ⟨j,rfl⟩ := hr.2 i
        rw [hz _ j (by simp [term,hi]),smul_zero]
    · obtain ⟨i,hi⟩ := not_forall.mp he
      have hz (u : Word e) : B (term x y h r u) = 0 :=
        hz _ i (by simp [term,hi])
      simp [signed,hz,he]
  · have hns : ¬Function.Surjective r :=
      fun hs => hr ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
    obtain ⟨i,hi⟩ := not_forall.mp hns
    push Not at hi
    rw [if_neg (fun he => hr he.1)]
    apply signed_unused i
    intro t
    have hv : term x y h r (insert i t) = term x y h r t := by
      ext j
      simp [term,hi j]
    rw [hv]

lemma term_sum (B : MultiAdd e H A) (hB : Symmetric B) (x y : Fin e → I)
    (h : Fin e → H) (r : Fin e → Fin e) :
    signed univ (fun u => B (term x y h r u)) =
      if Function.Bijective r ∧ ∀ i, x (r i) = y i then ((-1:ℤ)^e) • B h else 0 :=
  term_sum_raw B hB (fun _ i => B.map_coord_zero i) x y h r

lemma mixed_sum (B : MultiAdd e H A) (hB : Symmetric B)
    (x y : Fin e → I) (h : Fin e → H) :
    signed univ (fun t => B (inputs x h t ∘ y)) =
      ∑ r : Fin e → Fin e, if Function.Bijective r ∧ ∀ i, x (r i) = y i
        then ((-1:ℤ)^e) • B h else 0 := by
  have hd (t) : B (inputs x h t ∘ y) = ∑ r, B (term x y h r t) :=
    B.map_sum (α := fun _ => Fin e)
      (fun i j => if j ∈ t ∧ x j = y i then h j else 0)
  simp only [hd]
  rw [signed_sum _ (fun t r => B (term x y h r t))]
  exact sum_congr rfl fun r _ => term_sum B hB x y h r

theorem mixed_test [Fintype D] [Fintype I] (a : D → Fin e → I)
    (ha : Function.Injective (fun z => multiplicity (a z)))
    (B : D → MultiAdd e H A) (hB : ∀ z, Symmetric (B z)) (z : D) (h : Fin e → H) :
    signed univ (fun t => ∑ j, B j (inputs (a z) h t ∘ a j)) =
      (∏ i, (multiplicity (a z) i).factorial) • (((-1:ℤ)^e) • B z h) := by
  rw [signed_sum _ (fun t j => B j (inputs (a z) h t ∘ a j)),sum_eq_single_of_mem z (mem_univ z)]
  · rw [mixed_sum _ (hB z),← sum_filter,sum_const,matching_count]
  · intro j _ hj
    rw [mixed_sum _ (hB j)]
    apply sum_eq_zero
    exact fun _ _ => if_neg (fun he => hj (ha (matching_necessary he.1 he.2)))

#print axioms mixed_test
end Cyclic.Orders.Moments
end
