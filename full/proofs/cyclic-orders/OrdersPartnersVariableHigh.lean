import OrdersPartnersVariableRows
import OrdersUnitsHighDefs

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

lemma freeze_list {r : ℕ} (hr : r ≤ M) (Q : Fin r → H → ℝ)
    (hq : ∀ i, NP j M (Q i)) :
    ∃ A, Catalog j ((M+2)*M) A ∧ ∀ z : Fin r → ℤ, (∀ i, |z i| ≤ (2:ℤ)^M) →
      (fun x => ∑ i, (z i:ℝ)*Q i x) ∈ A := by
  let v := fun a : Fin r → Freeze.Digit M => fun x => ∑ i, ((a i).val:ℝ)*Q i x
  refine ⟨univ.image v,⟨?_,?_⟩,?_⟩
  · apply card_image_le.trans
    rw [card_univ]
    exact (Freeze.card_rows M r).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr))
  · intro f hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp hf
    exact (NP.combination hq (fun i => ((a i).val:ℝ))).mono (by rw [Fintype.card_fin];gcongr;omega)
  intro z hz
  exact mem_image.mpr ⟨fun i => ⟨z i,mem_Icc.mpr (abs_le.mp (hz i))⟩,mem_univ _,rfl⟩

theorem high (k j : ℕ) (hh : HighSingle k j) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ {H : Type} [AddCommGroup H] {M L d : ℕ}, 2 ≤ M →
    ∀ {S : Finset (H → ℝ)}, Catalog j M S → ∀ P : Fin d → H → ℝ,
    ∃ A, Catalog (j-1) (M+(M^a+2)*M^a) A ∧
      ∀ f ∈ S, ∀ (c : Params k H) (u : Word k), j < u.card → Row L P A c (diff u f c) := by
  obtain ⟨a,ha,h⟩ := hh
  refine ⟨a,ha,?_⟩
  intro H _ M L d hM S hs P
  have hl (f) (hf : f ∈ S) :
      ∃ T, Catalog (j-1) ((M^a+2)*M^a) T ∧
        ∀ (c : Params k H) (u : Word k), j < u.card → Row L P T c (diff u f c) := by
    obtain ⟨r,hr,Q,hQ,he⟩ := h hM (hs.2 _ hf)
    obtain ⟨T,ht,ht'⟩ := freeze_list hr Q hQ
    refine ⟨T,ht,?_⟩
    intro c u hu
    obtain ⟨z,hz,hz'⟩ := he c u hu
    refine ⟨fun _ _ => 0,fun w x => ∑ i, (z w i:ℝ)*Q i x,fun _ _ => by simp,
      fun w => ht' _ (hz w),?_⟩
    simpa only [Int.cast_zero,zero_mul,sum_const_zero,zero_add] using hz'
  choose! T hT ht using hl
  refine ⟨S.biUnion T,⟨?_,?_⟩,?_⟩
  · apply card_biUnion_le.trans
    refine (sum_le_sum (fun f hf => (hT f hf).1)).trans ?_
    rw [sum_const,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ hs.1
  · intro f hf
    obtain ⟨g,hg,hf⟩ := mem_biUnion.mp hf
    exact ((hT g hg).2 _ hf).mono (Nat.le_add_left _ _)
  intro f hf c u hu
  exact (ht f hf c u hu).weaken (fun _ h' => mem_biUnion.mpr ⟨f,hf,h'⟩)

#print axioms high

end Cyclic.Orders.Agreement.Variable
end
