import OrdersDescentNPBalls
import Mathlib.Data.Int.Interval

/-! Freezing the integral multipliers costs a finite alphabet, not a
density loss. Each resulting candidate has the original degree. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {e L r M : ℕ}

namespace Freeze

abbrev Digit (L : ℕ) := ↥(Icc (-((2:ℤ)^L)) ((2:ℤ)^L))

theorem card_digit (L : ℕ) : Fintype.card (Digit L) ≤ 2^(L+2) := by
  rw [Fintype.card_coe,Int.card_Icc,Int.toNat_le]
  push_cast
  rw [pow_add]
  linarith only [one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n := L)]

theorem card_rows (L r : ℕ) : Fintype.card (Fin r → Digit L) ≤ 2^((L+2)*r) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left (card_digit L) _

theorem single {f : H → ℝ} (hf : (npBalls H e L).near r f) :
    ∃ T : Finset (H → ℝ), T.card ≤ 2^((L+2)*r) ∧
      (∀ g ∈ T, NP e (r*L) g) ∧ ∀ x, ∃ g ∈ T, f x = g x := by
  obtain ⟨z,F,hz,hF,he⟩ := npBalls_iff.mp hf
  let C := fun (a : Fin r → Digit L) x => ∑ i, ((a i).val:ℝ) * F i x
  refine ⟨univ.image C,card_image_le.trans (card_univ.le.trans (card_rows L r)),?_,?_⟩
  · intro g hg
    obtain ⟨a,_,rfl⟩ := mem_image.mp hg
    simpa only [C,Fintype.card_fin] using NP.combination hF (fun i => ((a i).val:ℝ))
  · intro x
    let a : Fin r → Digit L := fun i => ⟨z i x,mem_Icc.mpr (abs_le.mp (hz i x))⟩
    exact ⟨C a,mem_image_of_mem _ (mem_univ _),he x⟩

end Freeze

theorem npBalls_candidates {S : Finset (H → ℝ)}
    (hS : ∀ f ∈ S, (npBalls H e L).near r f) :
    ∃ T : Finset (H → ℝ), T.card ≤ S.card * 2^((L+2)*r) ∧
      (∀ g ∈ T, NP e (r*L) g) ∧ ∀ f ∈ S, ∀ x, ∃ g ∈ T, f x = g x := by
  choose! T ht hg he using fun f hf => Freeze.single (hS f hf)
  refine ⟨S.biUnion T,?_,?_,?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum ht).trans_eq (by rw [sum_const,smul_eq_mul]))
  · intro g h
    obtain ⟨f,hf,hg'⟩ := mem_biUnion.mp h
    exact hg f hf g hg'
  · intro f hf x
    obtain ⟨g,hg',hfg⟩ := he f hf x
    exact ⟨g,mem_biUnion.mpr ⟨f,hf,hg'⟩,hfg⟩

theorem npBalls_candidates_bits {S : Finset (H → ℝ)}
    (hS : ∀ f ∈ S, (npBalls H e L).near r f) (hc : S.card ≤ 2^M) :
    ∃ T : Finset (H → ℝ), T.card ≤ 2^(M+(L+2)*r) ∧
      (∀ g ∈ T, NP e (r*L) g) ∧ ∀ f ∈ S, ∀ x, ∃ g ∈ T, f x = g x := by
  obtain ⟨T,ht,hg,he⟩ := npBalls_candidates hS
  exact ⟨T,ht.trans (by rw [pow_add];exact Nat.mul_le_mul_right _ hc),hg,he⟩

#print axioms npBalls_candidates
#print axioms npBalls_candidates_bits
end Cyclic.Orders.Agreement
end
