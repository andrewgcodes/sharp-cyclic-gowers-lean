import OrdersCoordLowerDefs
import OrdersDenomBalanceTruncate
import SharpNetworkDichotomyHorizontal

/-! A continuous, lattice-preserving homomorphism either covers all
horizontal coordinates or misses a nonzero integral horizontal character.
No restriction is placed on the steps of the groups. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Joining
open Balance Sharp.Vertical MeasureTheory
open Sharp (Z)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d e a p m r : ℕ} {G : Model d} {K : Model a} {J : Model e}

open Sharp.Obstruction.Joint (matrix_of_integral matrix_alternative)

lemma first_log (J : Model e) (x : Vec e) : Trunc.drop J 2 (J.log x) = Trunc.drop J 2 x := by
  funext i
  have he := J.log_diff (x := x) (y := 0) (k := 1) (J.level_one x)
    (Trunc.key J 2 i) (Nat.le_of_lt_succ (Trunc.key_low J 2 i))
  simpa only [J.log_zero,Pi.zero_apply,sub_zero] using! he

theorem horizontal (π : G.Hom J) (hπ : Continuous π.toFun) :
    (∃ l, Horizontal J l ∧ ∀ x, pairing l (π.toFun x) = 0) ∨
    (∀ y : Vec e, ∃ x, J.Agree 2 (π.toFun x) y) := by
  let P := (LinearMap.funLeft ℝ ℝ (Trunc.key J 2)).comp (fderiv ℝ π.toFun 0).toLinearMap
  have he (x : Vec d) : Trunc.drop J 2 (π.toFun x) = P (G.log x) := by
    rw [← first_log J,π.log_map hπ]
    rfl
  have hi (j) : integral (P (axis j 1)) := by
    rw [← G.log_axis j 1,← he]
    exact Trunc.drop_integral _ _ (π.lattice _ (integral_unit j))
  obtain ⟨A,hA⟩ := matrix_of_integral P hi
  rcases matrix_alternative A with ⟨l,hl,hz⟩|hs
  · refine Or.inl ⟨Trunc.pad J 2 l,⟨?_,?_⟩,?_⟩
    · intro h
      apply hl
      funext i
      simpa only [Trunc.pad_key,Pi.zero_apply] using congrFun h (Trunc.key J 2 i)
    · intro i hi
      exact Trunc.pad_high J 2 _ (by have := J.positive i; omega)
    · intro x
      rw [Trunc.pairing_drop,he,hA,hz]
  right
  intro y
  obtain ⟨x,hx⟩ := hs (Trunc.drop J 2 y)
  have hy : Trunc.drop J 2 (π.toFun (G.exp x)) = Trunc.drop J 2 y := by
    rw [he,G.log_exp,hA]
    exact hx
  refine ⟨G.exp x,fun i hi => ?_⟩
  obtain ⟨i,rfl⟩ := Trunc.key_surj J 2 i hi
  exact congrFun hy i

lemma horizontal_mul {l : Z d} (hl : Horizontal G l) (x y : Vec d) :
    pairing l (G.mul x y) = pairing l x + pairing l y := by
  rw [← map_add]
  simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : G.w i = 1
  · rw [G.mul_low (G.level_one x) (G.level_one y) i (by omega)]
  · simp [hl.2 i hi]

lemma horizontal_int {l : Z d} (hl : Horizontal G l) {x y : Vec d}
    (h : G.EquivMod x y) (hx : pairing l x = 0) : ∃ z : ℤ, pairing l y = z := by
  obtain ⟨b,hb,rfl⟩ := Model.equiv_iff.mp h
  rw [horizontal_mul hl,hx,zero_add]
  exact pairing_whole _ hb

#print axioms horizontal
#print axioms horizontal_int

end Cyclic.Orders.Nil.Lower.Joining
end
