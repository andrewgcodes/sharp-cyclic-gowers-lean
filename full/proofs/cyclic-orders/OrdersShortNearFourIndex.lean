import OrdersShortNearFourCount

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Width
open Matrix
open scoped Matrix


variable {r : ℕ} {A B : Mat r}

abbrev Residue (A : Mat r) := (Z r) ⧸ LinearMap.range A.mulVecLin

lemma finite_residue (ha : A.det ≠ 0) : Finite (Residue A) :=
  (Nat.card_pos_iff.mp ((card_range ha).symm ▸ Int.natAbs_pos.mpr ha)).2

def digit {N : ℕ} (x : Fin r → Fin N) : Z r := fun i => ((x i).val:ℤ)

lemma digit_inj (N : ℕ) : Function.Injective (digit (N := N) (r := r)) := by
  intro x y h
  ext i
  exact_mod_cast (show ((x i).val:ℤ) = (y i).val from congrFun h i)

lemma digit_size {N : ℕ} (x y : Fin r → Fin N) (i : Fin r) :
    ((digit x - digit y) i).natAbs < N := by
  change ((↑(x i).val : ℤ) - ↑(y i).val).natAbs < _
  omega

theorem mass_le (hA : A.det ≠ 0) (h : Greedy A B) :
    mass A B ≤ 2^r * A.det.natAbs := by
  let n := ∑ i, weight A (B.col i)
  have hs (j : Fin r) : weight A (B.col j) < 2^n :=
    lt_of_le_of_lt (single_le_sum (f := fun i => weight A (B.col i))
      (fun i _ => Nat.zero_le _) (mem_univ j)) Nat.lt_two_pow_self
  have hm : portion A B (2^n) = mass A B := by
    apply prod_congr rfl
    intro i _
    rw [factor,if_pos (hs i)]
  let _ := finite_residue hA
  let _ := Fintype.ofFinite (Residue A)
  let g : (Fin r → Fin (2^n)) → Residue A := fun x => Submodule.Quotient.mk (digit x)
  have hf (t : Residue A) : Fintype.card {x // g x = t} * portion A B (2^n) ≤ 2^r * (2^n)^r := by
    let X := {x // g x = t}
    cases isEmpty_or_nonempty X with
    | inl h => change Fintype.card X * _ ≤ _;simp
    | inr hX =>
      let o := Classical.arbitrary X
      have hmem (x : X) : digit x.val - digit o.val ∈ LinearMap.range A.mulVecLin :=
        (Submodule.Quotient.eq _).mp (x.property.trans o.property.symm)
      choose f he using fun x : X => (show ∃ z, A *ᵥ z = digit x.val - digit o.val from hmem x)
      apply packing hA h n f
      · intro x y heq
        apply Subtype.ext
        apply digit_inj
        have hx := he x
        rw [heq,he] at hx
        exact sub_left_inj.mp hx.symm
      intro x y
      rw [mulVec_sub,he,he,sub_sub_sub_cancel_right]
      exact height_lt (by positivity) (digit_size x.val y.val)
  have hh := count g hf
  rw [hm,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← Nat.card_eq_fintype_card (α := Residue A),card_range hA] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (2^n)^r from by positivity)
  exact hh.trans_eq (by ring)

#print axioms mass_le
end Width
end Cyclic.Orders.NearFour
end
