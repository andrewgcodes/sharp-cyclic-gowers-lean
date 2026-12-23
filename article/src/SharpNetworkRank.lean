import SharpNetworkEnergy
import U3DenomWeak

/-! Turn the integral affine dimension into rational linear rank at cost one.
The ambient rank and the actual integer entries are unrestricted. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

namespace Quad
variable {ι : Type} [Fintype ι] {d n : ℕ} {lab : ι → Z d} {w : ι → ℝ} {t : ℝ}

open Module
open Cube (len len_pos)

def ratHom (d : ℕ) : Z d →+ VecQ d :=
  AddMonoidHom.mk' rat (by
    intro x y
    funext i
    exact Int.cast_add _ _)

lemma rational_rank {A : Finset (Z d)} (ha : A.Nonempty) :
    rank A ≤ finrank ℤ (vectorSpan ℤ (A : Set (Z d))) + 1 := by
  obtain ⟨a,ha⟩ := ha
  let M := vectorSpan ℤ (A : Set (Z d))
  let b := Module.finBasis ℤ M
  let f := fun i => rat (b i).val
  let R := insert (rat a) (univ.image f)
  let W := Submodule.span ℚ (R : Set (VecQ d))
  have he (v : M) : rat v.val ∈ W := by
    have hh := congrArg (fun u : M => ratHom d (M.subtype u)) (b.sum_repr v)
    simp only [map_sum,map_smul,map_zsmul] at hh
    change ratHom d (M.subtype v) ∈ W
    rw [← hh]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_of_tower_mem
    exact Submodule.subset_span (show f i ∈ R by
      exact mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))
  have hs : Submodule.span ℚ (rat '' (A : Set (Z d))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hd : x - a ∈ M := vsub_mem_vectorSpan ℤ hx ha
    have hh := he ⟨x-a,hd⟩
    have hc : rat a ∈ W := Submodule.subset_span (show rat a ∈ R from mem_insert_self _ _)
    change ratHom d (x-a) ∈ W at hh
    rw [map_sub] at hh
    change ratHom d a ∈ W at hc
    have hu := W.add_mem hh hc
    rw [sub_add_cancel] at hu
    exact hu
  apply (Submodule.finrank_mono hs).trans
  have hW : finrank ℚ W ≤ R.card := by
    have h := finrank_span_le_card (R := ℚ) (R : Set (VecQ d))
    rw [show (R : Set (VecQ d)).toFinset = R by ext; simp] at h
    exact h
  apply hW.trans
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])

lemma from_energy {A : Finset (Z d)} (hn : 2 ≤ n) (ha : A.Nonempty)
    (he : len A^3 / 2^(42*n) ≤ (A.addEnergy A:ℝ)) :
    ∃ W ⊆ A, rank W ≤ 71361*n ∧ len A / 2^(31220*n) ≤ len W := by
  obtain ⟨B,hb,hsize,hd⟩ := U3.Analytic.bsg (a := 42) ha hn (by decide) he
  have h₁ : len A / 2^(892*n) ≤ len B := hsize
  have hne : B.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((div_pos (len_pos ha) (by positivity)).trans_le h₁))
  obtain ⟨W,hw,hw',h₀,hf⟩ := U3.Denom.weak 892 n B hne hd
  refine ⟨W,hw.trans hb,(rational_rank hw').trans ?_,?_⟩
  · omega
  · apply le_trans _ h₀
    have h := div_le_div_of_nonneg_right h₁ (show (0:ℝ) ≤ 2^(34*892*n) by positivity)
    rw [div_div,← pow_add,show 892*n+34*892*n = 31220*n by ring] at h
    exact h

#print axioms rational_rank
#print axioms from_energy

end Quad
end Cyclic.Sharp
end
