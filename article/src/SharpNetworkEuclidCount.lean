import SharpNetworkEuclidDefs

/-! A proper rational span misses a coordinate vector. Translating in that
direction gives m disjoint copies in a slightly larger grid box. -/

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset Filter MeasureTheory
open scoped Classical Pointwise BigOperators Topology
set_option autoImplicit false
variable {d n R m : ℕ}

open Module

lemma missing_direction (W : Finset (Z d)) (hr : rank W < d) :
    ∃ i : Fin d, (Pi.single i (1:ℚ) : VecQ d) ∉
      Submodule.span ℚ (rat '' (W : Set (Z d))) := by
  by_contra! h
  let V := Submodule.span ℚ (rat '' (W : Set (Z d)))
  have he : V = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    have ht : ∑ j, x j • (Pi.single j (1:ℚ) : VecQ d) = x := by
      simp only [← Pi.single_smul',smul_eq_mul,mul_one]
      exact univ_sum_single x
    rw [← ht]
    exact V.sum_mem fun i _ => V.smul_mem _ (h i)
  change finrank ℚ V < d at hr
  rw [he,finrank_top,finrank_pi,Fintype.card_fin] at hr
  exact (lt_irrefl _ hr)

def move (i : Fin d) (x : Z d × ℕ) : Z d :=
  x.1 + Pi.single i (x.2:ℤ)

lemma move_rat (i : Fin d) (x : Z d) (j : ℕ) :
    rat (move i (x,j)) = rat x + (j:ℚ) • (Pi.single i (1:ℚ) : VecQ d) := by
  funext k
  by_cases h : k = i <;> simp [move,rat,h]

lemma move_inj {W : Finset (Z d)} {i : Fin d} (hi : (Pi.single i (1:ℚ) : VecQ d) ∉
    Submodule.span ℚ (rat '' (W : Set (Z d)))) (m : ℕ) :
    Set.InjOn (move i) (↑(W ×ˢ range m) : Set (Z d × ℕ)) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
  let V := Submodule.span ℚ (rat '' (W : Set (Z d)))
  have hu (u) (h : u ∈ W) : rat u ∈ V :=
    Submodule.subset_span (Set.mem_image_of_mem _ h)
  have hm := congrArg rat he
  rw [move_rat,move_rat] at hm
  have hd : ((a:ℚ)-b) • (Pi.single i (1:ℚ) : VecQ d) = rat y - rat x := by
    rw [sub_smul]
    rw [show rat y = rat x + (a:ℚ) • (Pi.single i (1:ℚ) : VecQ d) -
      (b:ℚ) • (Pi.single i (1:ℚ) : VecQ d) by rw [hm,add_sub_cancel_right]]
    abel
  have hab : a = b := by
    by_contra e
    apply hi
    have hn : (a:ℚ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
    apply (Submodule.smul_mem_iff V hn).mp
    rw [hd]
    exact V.sub_mem (hu y (mem_product.mp hy).1) (hu x (mem_product.mp hx).1)
  subst b
  exact Prod.ext (add_right_cancel he) rfl

lemma move_mem {i : Fin d} {x : Z d} {a : ℕ} (hx : x ∈ tile d R m)
    (ha : a ∈ range m) : move i (x,a) ∈ tile d (R+1) m := by
  have h := mem_Icc.mp hx
  have ha' := mem_range.mp ha
  apply mem_Icc.mpr
  constructor <;> intro j <;>
    have h₁ : -((R*m:ℕ):ℤ) ≤ x j := h.1 j <;>
    have h₂ : x j ≤ ((R*m:ℕ):ℤ) := h.2 j <;>
    simp only [move,Pi.add_apply,Pi.single_apply,Nat.succ_mul,Nat.cast_add] <;>
    split <;> omega

theorem grid_count {W : Finset (Z d)} (hm : 0 < m)
    (hw : W ⊆ tile d R m) (hr : rank W < d) :
    W.card * m ≤ (2*R+3)^d * m^d := by
  obtain ⟨i,hi⟩ := missing_direction W hr
  have h : (W ×ˢ range m).card ≤ (tile d (R+1) m).card := by
    apply card_le_card_of_injOn (move i) _ (move_inj hi m)
    rintro ⟨x,a⟩ h
    exact move_mem (hw (mem_product.mp h).1) (mem_product.mp h).2
  rw [card_product,card_range,tile,Pi.card_Icc,prod_const,card_univ,Fintype.card_fin,
    Int.card_Icc] at h
  refine h.trans ?_
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.succ_mul,add_mul,mul_assoc]
  omega

#print axioms grid_count

end Cyclic.Sharp.Euclid
end
