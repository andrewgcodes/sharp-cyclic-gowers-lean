import OrdersOrderedFlagDefs
import OrdersFlagDefs
import OrdersUnitsNearFourAffine
import OrdersOrderedNearFourReal

noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m k n r b a c : ℕ}

namespace Digit
open scoped Pointwise

def floorZ (v : Vec m) : Sharp.Z m := fun i => ⌊v i⌋

def alphabet (m n : ℕ) : Finset (Sharp.Z m) :=
  let I := Finset.Icc (-((2:ℤ)^n)) ((2:ℤ)^n)
  univ.image (fun x : Fin m → I => fun i => (x i).val)

theorem alphabet_mem {u : Sharp.Z m} :
    u ∈ alphabet m n ↔ ∀ i, (u i).natAbs ≤ 2^n := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    intro i
    have hp := mem_Icc.mp (x i).property
    have he : ((2^n:ℕ):ℤ) = 2^n := by norm_cast
    dsimp
    omega
  intro h
  refine mem_image.mpr ⟨fun i => ⟨u i,mem_Icc.mpr ?_⟩,mem_univ _,rfl⟩
  have he : ((2^n:ℕ):ℤ) = 2^n := by norm_cast
  have := h i
  omega

theorem alphabet_card (m n : ℕ) : (alphabet m n).card ≤ 2^((n+2)*m) := by
  unfold alphabet
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
  apply Nat.pow_le_pow_left
  rw [Int.card_Icc,pow_add]
  have he : ((2^n:ℕ):ℤ) = 2^n := by norm_cast
  have hn : 1 ≤ 2^n := Nat.one_le_two_pow
  omega

variable [NeZero p] {Z : ZMod p → Vec m} {U : Fin m → ZMod p}

theorem error_mem (hZ : Lifts n Z) (x y : ZMod p) (i : Fin m) :
    ((floorZ (defect Z (x,y)) i):ℝ) = defect Z (x,y) i := by
  obtain ⟨k,hk⟩ := hZ.affineLift x y i
  change defect Z (x,y) i = k at hk
  simp [floorZ,hk]

theorem centered_error (U : Fin m → ZMod p) (x y : ZMod p) :
    ∃ z ∈ alphabet m 1, ∀ i, (z i:ℝ) = defect (CenterGuard.tuple U) (x,y) i := by
  choose z hz using CenterGuard.affine U x y
  refine ⟨z,alphabet_mem.mpr ?_,fun i => (hz i).symm⟩
  intro i
  have hm (x) : |CenterGuard.tuple U x i| ≤ 1/2 := center_bound _
  have hh : |(z i:ℝ)| ≤ 2 := by
    rw [← hz,Pi.sub_apply,Pi.add_apply]
    exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (hm (x+y))).trans
      (by linarith [hm x,hm y]))
  rw [← Int.cast_abs,← Int.natCast_natAbs] at hh
  exact_mod_cast (show ((z i).natAbs : ℝ) ≤ 2^1 by simpa using hh)

def defects (Z : ZMod p → Vec m) : Finset (Sharp.Z m) :=
  (Cube.values (defect Z)).image floorZ

theorem defects_card (hZ : Lifts n Z) : (defects Z).card ≤ 2^n :=
  card_image_le.trans hZ.regular

theorem digit_regular (hZ : Lifts n Z) {u : ZMod p → Sharp.Z m}
    (hu : ∀ x i, (u x i:ℝ) = Z x i - CenterGuard.tuple U x i) :
    Regular (4*n) u := by
  have hs : Cube.values (defect u) ⊆ defects Z - alphabet m 1 := by
    intro v hv
    simp only [Cube.values,mem_image] at hv
    obtain ⟨⟨x,y⟩,_,rfl⟩ := hv
    obtain ⟨w,hw,he⟩ := centered_error U x y
    refine mem_sub.mpr ⟨floorZ (defect Z (x,y)),
      mem_image_of_mem _ (Cube.value_mem _ _),w,hw,?_⟩
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [Pi.sub_apply,Int.cast_sub,error_mem hZ,he]
    simp only [defect,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,hu]
    abel
  apply (card_le_card hs).trans
  refine card_sub_le.trans ((Nat.mul_le_mul (defects_card hZ) (alphabet_card m 1)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := hZ.size; omega)

theorem digit_alphabet (hn : 2 ≤ n) (hZ : Lifts n Z) {u : ZMod p → Sharp.Z m}
    (hu : ∀ x i, (u x i:ℝ) = Z x i - CenterGuard.tuple U x i) :
    Cube.len (univ.image u) ≤ 2^(4*n^2) := by
  have hsub : univ.image u ⊆ alphabet m (n+1) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    apply alphabet_mem.mpr
    intro i
    have hh : |(u x i:ℝ)| ≤ 2^(n+1) := by
      rw [hu,pow_succ]
      apply (abs_sub _ _).trans
      have he : |CenterGuard.tuple U x i| ≤ 1/2 := center_bound _
      linarith [one_le_pow₀ (n := n) (show (1:ℝ) ≤ 2 by norm_num),hZ.bound x i]
    rw [← Int.cast_abs,← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  rw [GraphLift.len_card_iff]
  refine ((card_le_card hsub).trans (alphabet_card _ _)).trans
    (Nat.pow_le_pow_right (by decide) ?_)
  have hm := hZ.size
  apply (Nat.mul_le_mul (show n+1+2 ≤ 4*n by omega) hm).trans_eq
  ring

end Digit
end Cyclic.Orders.Flag
end
