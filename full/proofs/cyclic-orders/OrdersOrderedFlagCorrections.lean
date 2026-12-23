import OrdersOrderedFlagDigits

/-! One correction list for every base point and every face.
An insertion of a new direction contributes one lift defect and one
allowed step correction. -/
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
variable [NeZero p] {Z : ZMod p → Vec m} {U : Fin m → ZMod p}
    {T : Finset (Sharp.Z m)} {u : ZMod p → Sharp.Z m}
    {h : X p r} {y : Fin r → Vec m}

def stepList (Z : ZMod p → Vec m) (T : Finset (Sharp.Z m)) :=
  insert (0 : Sharp.Z m) (defects Z + T)

theorem stepList_card (hn : 2 ≤ n) (hZ : Lifts n Z) (hT : T.card ≤ 2^n) :
    (stepList Z T).card ≤ 2^(3*n) := by
  have h1 : (defects Z + T).card ≤ 2^(n+n) := by
    rw [pow_add]
    exact Finset.card_add_le.trans (Nat.mul_le_mul (defects_card hZ) hT)
  apply (card_insert_le _ _).trans
  have h2 := Nat.one_le_two_pow (n := n+n)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (show n+n+1 ≤ 3*n by omega))
  rw [pow_succ]
  omega

theorem corrections_card (hn : 2 ≤ n) (hZ : Lifts n Z) (hT : T.card ≤ 2^n) :
    (r • stepList Z T).card ≤ 2^((3*r)*n) := by
  rw [← GraphLift.len_card_iff]
  refine (Cube.len_sum _ r).trans ((pow_le_pow_left₀ (Cube.len_nonneg _)
    ((GraphLift.len_card_iff _).mpr (stepList_card hn hZ hT)) _).trans_eq ?_)
  rw [← pow_mul,show 3*n*r = 3*r*n by ring]

theorem step_word (hZ : Lifts n Z)
    (hy : ∀ i, ∃ v ∈ T, ∀ j, y i j = Z (h i) j + (v j:ℝ))
    (x : ZMod p) (s : Word r) :
    ∃ z ∈ s.card • stepList Z T,
      ∀ j, (z j:ℝ) = Z x j + (∑ i ∈ s, y i j) - Z (Gowers.vertex h x s) j := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,by simp,fun i => by simp [Gowers.vertex]⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,he⟩ := hy i
    obtain ⟨z,hz,hz'⟩ := ih
    let a := Gowers.vertex h x s
    let d := floorZ (defect Z (a,h i))
    have hd : d ∈ defects Z := mem_image_of_mem _ (Cube.value_mem _ _)
    have ha : Gowers.vertex h x (insert i s) = a + h i := by
      simp only [a,Gowers.vertex,sum_insert hi]
      abel
    refine ⟨z+(d+v),?_,fun j => ?_⟩
    · rw [card_insert_of_notMem hi,succ_nsmul]
      exact add_mem_add hz (mem_insert_of_mem (add_mem_add hd hv))
    · rw [sum_insert hi,ha,Pi.add_apply,Pi.add_apply,Int.cast_add,Int.cast_add,hz',he]
      have hh : (d j:ℝ) = Z a j + Z (h i) j - Z (a+h i) j := error_mem hZ a (h i) j
      rw [hh]
      unfold a
      abel

theorem carries (hZ : Lifts n Z)
    (hu : ∀ x i, (u x i : ℝ) = Z x i - CenterGuard.tuple U x i)
    (hy : ∀ i, ∃ v ∈ T, ∀ j, y i j = Z (h i) j + (v j:ℝ))
    {x : ZMod p} {s : Word r} {v : Sharp.Z m}
    (hv : ∀ j, CenterGuard.tuple U (Gowers.vertex h x s) j + (v j:ℝ) = Z x j + ∑ i ∈ s, y i j) :
    v - u (Gowers.vertex h x s) ∈ r • stepList Z T := by
  obtain ⟨z,hz,he⟩ := step_word hZ hy x s
  have hh : v - u (Gowers.vertex h x s) = z := by
    funext j
    apply Int.cast_injective (α := ℝ)
    rw [Pi.sub_apply,Int.cast_sub,hu,he]
    linarith only [hv j]
  rw [hh]
  exact nsmul_subset_nsmul_right (mem_insert_self _ _)
    (s.card_le_univ.trans_eq (Fintype.card_fin r)) hz

omit [NeZero p] in
theorem correct_bound (hn : 2 ≤ n) (hZ : Lifts n Z)
    (hT : ∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^n)
    (hy : ∀ i, ∃ v ∈ T, ∀ j, y i j = Z (h i) j + (v j:ℝ))
    {x : ZMod p} {s : Word r} {v : Sharp.Z m}
    (hv : ∀ j, CenterGuard.tuple U (Gowers.vertex h x s) j + (v j:ℝ) = Z x j + ∑ i ∈ s, y i j) :
    v ∈ alphabet m ((2*r+3)*n) := by
  apply alphabet_mem.mpr
  intro j
  have hs : |∑ i ∈ s, y i j| ≤ r * ((2:ℝ)^n+2^n) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g := fun _ => (2:ℝ)^n+2^n) ?_).trans ?_
    · intro i _
      obtain ⟨z,hz,he⟩ := hy i
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add (hZ.bound _ _) ?_)
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast hT z hz j
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (s.card_le_univ.trans_eq (Fintype.card_fin r)))
      (by positivity)
  have h₁ : |(v j : ℝ)| ≤ (2*(r:ℝ)+2)*2^n := by
    have ha : |CenterGuard.tuple U (Gowers.vertex h x s) j| ≤ 1/2 := center_bound _
    rw [show (v j : ℝ) = _ from eq_sub_of_add_eq' (hv j)]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) ha).trans ?_)
    linarith [hZ.bound x j,one_le_pow₀ (n:=n) (show (1:ℝ) ≤ 2 by norm_num)]
  have h₂ : 2*(r:ℝ)+2 ≤ 2^(2*r+2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=2*r+2)).le
  have h₃ : |(v j : ℝ)| ≤ 2^((2*r+3)*n) := by
    apply (h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ 2^n))).trans
    rw [← pow_add]
    have hle := Nat.le_mul_of_pos_right (2*r+2) (by omega : 0<n)
    exact pow_le_pow_right₀ (by norm_num) (by rw [show (2*r+3)*n = (2*r+2)*n+n by ring];omega)
  rw [← Int.cast_abs,← Int.natCast_natAbs] at h₃
  exact_mod_cast h₃

end Digit
end Cyclic.Orders.Flag
end
