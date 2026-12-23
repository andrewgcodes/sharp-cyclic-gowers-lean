import OrdersLowerClock

/-! Joint horizontal and clock projection. The single clock coordinate
is retained alongside all horizontal coordinates of the target. The
integral obstruction may involve the clock alone. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance Sharp.Vertical Module
open scoped Classical Matrix
set_option autoImplicit false
open Sharp (Z)
open Sharp.Obstruction.Joint (matrix_of_integral matrix_alternative)
open Joining (first_log)
variable {d e a b m r : ℕ} {G : Model d} {J : Model e} {K : Model a}

namespace Joint
open Period (H tick tick_mul)

private def combine (L : Vec d →ₗ[ℝ] Vec a) (A : Vec d →ₗ[ℝ] ℝ) :
    Vec d →ₗ[ℝ] Vec (a+1) where
  toFun x := Fin.cons (A x) (L x)
  map_add' x y := by
    funext j
    cases j using Fin.cases <;> simp
  map_smul' c x := by
    funext j
    cases j using Fin.cases <;> simp

private lemma combine_apply (L : Vec d →ₗ[ℝ] Vec a) (A : Vec d →ₗ[ℝ] ℝ) (x : Vec d) :
    combine L A x = Fin.cons (A x) (L x) := rfl

private lemma pair_cons (l : Z (a+1)) (t : ℝ) (v : Vec a) :
    pairing l (Fin.cons t v) = pairing (fun j => l j.succ) v + (l 0:ℝ) * t := by
  change (∑ j, (l j:ℝ) * (Fin.cons t v : Vec (a+1)) j) =
    (∑ j : Fin a, (l j.succ:ℝ) * v j) + _
  rw [Fin.sum_univ_succ,add_comm]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem horizontal_coord (π : G.Hom K) (ψ : G.Hom J)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) (j : Fin e) (hj : J.w j = 1) :
    (∃ (l : Z a) (c : ℤ), (l ≠ 0 ∨ c ≠ 0) ∧ (∀ i, K.w i ≠ 1 → l i = 0) ∧
      ∀ x, pairing l (π.toFun x) + (c:ℝ) * ψ.toFun x j = 0) ∨
    ∀ x : Vec a, ∃ y, ψ.toFun y j = 0 ∧ K.Agree 2 (π.toFun y) x := by
  obtain ⟨L,hL⟩ := π.linearize hπ
  obtain ⟨A,hA⟩ := ψ.linearize hψ
  let P := combine ((LinearMap.funLeft ℝ ℝ (Trunc.key K 2)).comp L) ((LinearMap.proj j).comp A)
  have he (x : Vec d) : P (G.log x) = Fin.cons (ψ.toFun x j) (Trunc.drop K 2 (π.toFun x)) := by
    have h := J.log_diff (x := ψ.toFun x) (y := 0) (k := 1) (J.level_one _) j hj.le
    rw [J.log_zero,Pi.zero_apply,sub_zero,sub_zero] at h
    dsimp only [P,combine_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    change (Fin.cons (A (G.log x) j) (Trunc.drop K 2 (L (G.log x))) : Vec (Trunc.dim K 2 + 1)) = _
    rw [← hA,← hL,h,first_log]
  have hint (k) : integral (P (axis k 1)) := by
    rw [← G.log_axis k 1,he]
    intro t
    cases t using Fin.cases with
    | zero => exact ψ.lattice _ (integral_unit k) j
    | succ i => exact π.lattice _ (integral_unit k) (Trunc.key K 2 i)
  obtain ⟨B,hB⟩ := matrix_of_integral P hint
  rcases matrix_alternative B with ⟨u,hu,hz⟩|hs
  · left
    let v : Z (Trunc.dim K 2) := fun i => u i.succ
    refine ⟨Trunc.pad K 2 v,u 0,?_,fun i hi => Trunc.pad_high K 2 _ (by have := K.positive i; omega),?_⟩
    · by_cases hv : v = 0
      · right
        intro h0
        apply hu
        funext t
        cases t using Fin.cases with
        | zero => exact h0
        | succ i => exact congrFun hv i
      left
      intro hz
      apply hv
      funext i
      simpa only [Trunc.pad_key,Pi.zero_apply] using congrFun hz (Trunc.key K 2 i)
    intro x
    have h := hz (G.log x)
    rw [← hB,he,pair_cons] at h
    rw [Trunc.pairing_drop]
    exact h
  right
  intro x
  obtain ⟨z,hz⟩ := hs (Fin.cons (0:ℝ) (Trunc.drop K 2 x))
  have h : (Fin.cons (ψ.toFun (G.exp z) j) (Trunc.drop K 2 (π.toFun (G.exp z))) :
      Vec (Trunc.dim K 2 + 1)) = Fin.cons (0:ℝ) (Trunc.drop K 2 x) := by
    rw [← he,G.log_exp,hB]
    exact hz
  refine ⟨G.exp z,congrFun h 0,?_⟩
  have heq : Trunc.drop K 2 (π.toFun (G.exp z)) = Trunc.drop K 2 x :=
    funext fun k => congrFun h k.succ
  intro i hi
  obtain ⟨i,rfl⟩ := Trunc.key_surj K 2 i hi
  exact congrFun heq i

#print axioms horizontal_coord
end Joint

open Period (H tick tick_mul)

theorem clock_dichotomy (π : G.Hom (model m r)) (ψ : G.Hom (H J))
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) :
    (∃ (l : Z (dim m r)) (c : ℤ), (l ≠ 0 ∨ c ≠ 0) ∧
      (∀ i, (model m r).w i ≠ 1 → l i = 0) ∧
      ∀ x, pairing l (π.toFun x) + (c:ℝ) * tick J (ψ.toFun x) = 0) ∨
    ∀ x : Vec (dim m r), ∃ y, tick J (ψ.toFun y) = 0 ∧ (model m r).Agree 2 (π.toFun y) x :=
  by
    simpa only [tick_coord] using Joint.horizontal_coord π ψ hπ hψ
      (Period.key J none) (tick_weight J)

#print axioms clock_dichotomy
end Cyclic.Orders.Nil.Lower
end
