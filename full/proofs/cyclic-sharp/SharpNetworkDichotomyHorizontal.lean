import SharpObstructionDefs
import SharpCoordLinear
import SharpControlAdaptedLaw
import SharpControlKernelLattice
import SharpDenomBalanceLabels
import SharpNetworkProjectionRank

/-! A continuous lattice morphism has an integral horizontal matrix in
logarithmic coordinates. Failure of surjectivity is witnessed by a
nonzero integer character on the first layer. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Vertical Module
open scoped Classical Matrix
set_option autoImplicit false
variable {d e a b r : ℕ} {G : Model d} {J : Model e} {K : Model a}

namespace Joint

theorem filtered (π : G.Hom J) : Transfer.Filtered G J π.toFun := ⟨π.mul,π.level⟩

lemma horizontal_log (J : Model e) (x : Vec e) : part J 1 (J.log x) = part J 1 x := by
  funext i
  have h := J.log_diff (x := x) (y := 0) (k := 1) (J.level_one x)
    (place J 1 i).val (place J 1 i).property.le
  simpa only [J.log_zero,Pi.zero_apply,sub_zero] using! h

lemma matrix_of_integral (L : Vec d →ₗ[ℝ] Vec e)
    (hint : ∀ j, integral (L (axis j 1))) :
    ∃ A : Matrix (Fin e) (Fin d) ℤ, ∀ x, L x = (A.map (fun z => (z:ℝ))) *ᵥ x := by
  choose c hc using hint
  let A := Matrix.of (fun i j => c j i)
  have he : LinearMap.toMatrix' L = A.map (fun z => (z:ℝ)) := by
    ext i j
    have h : (Pi.single j 1 : Vec d) = axis j 1 := by ext; simp [axis,Pi.single_apply]
    rw [LinearMap.toMatrix'_apply,h]
    exact hc j i
  exact ⟨A,fun x => by rw [← he,LinearMap.toMatrix'_mulVec]⟩

lemma matrix_alternative (A : Matrix (Fin e) (Fin d) ℤ) :
    (∃ l : Z e, l ≠ 0 ∧ ∀ x : Vec d, pairing l ((A.map (fun z => (z:ℝ))) *ᵥ x) = 0) ∨
    Function.Surjective (A.map (fun z => (z:ℝ))).mulVecLin := by
  by_cases h : Function.Injective Aᵀ.mulVecLin
  · right
    have hr : Aᵀ.rank = e := (LinearMap.finrank_range_of_inj h).trans (finrank_fin_fun ℤ)
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [← Ext.rank_real,Matrix.transpose_map,Matrix.rank_transpose] at hr
    exact hr.trans (finrank_fin_fun ℝ).symm
  left
  have hn : ¬ Aᵀ.mulVecLin.ker ≤ ⊥ := fun hk =>
    h (LinearMap.ker_eq_bot.mp (le_bot_iff.mp hk))
  obtain ⟨l,hl,hl'⟩ := Set.not_subset.mp hn
  have hz : Aᵀ *ᵥ l = 0 := hl
  refine ⟨l,hl',?_⟩
  intro x
  change Split.cast l ⬝ᵥ (A.map (fun z => (z:ℝ))) *ᵥ x = _
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,← Matrix.transpose_map,
    Split.matrix_cast,hz,Split.cast_zero,zero_dotProduct]

theorem horizontal (π : G.Hom J) (hπ : Continuous π.toFun) :
    (∃ l, Horizontal J l ∧ ∀ x, pairing l (π.toFun x) = 0) ∨
    (∀ y : Horiz J, ∃ x, part J 1 (π.toFun x) = y) := by
  obtain ⟨L,hL⟩ := (filtered π).linearize hπ
  let P := (part J 1).comp L
  have he (x : Vec d) : part J 1 (π.toFun x) = P (G.log x) := by
    rw [← horizontal_log J,hL]
    rfl
  have hi (j) : integral (P (axis j 1)) := by
    rw [← axis_log G j 1,← he]
    intro k
    exact π.lattice _ (integral_unit j) (place J 1 k).val
  obtain ⟨A,hA⟩ := matrix_of_integral P hi
  rcases matrix_alternative A with ⟨l,hl,hz⟩|hs
  · left
    refine ⟨liftZ J 1 l,⟨liftZ_ne J 1 hl,liftZ_off J 1 l⟩,?_⟩
    intro x
    rw [pairing_liftZ,he,hA,hz]
  right
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨G.exp x,by rw [he,G.log_exp,hA];exact hx⟩

#print axioms matrix_alternative
#print axioms horizontal
end Joint
end Cyclic.Sharp.Obstruction
end
