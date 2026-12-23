import OrdersNetworkDropRows
import OrdersNetworkDropScalars

/-! Replace each real basis with copies indexed by a finite rational
scalar space. A common larger scalar space absorbs all coefficients
of all inclusions of intersections, at once. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {m d : ℕ} {ι : Type} [Fintype ι] {α : ℝ}
open Sharp.Vertical (realSpace realSpace_finrank realQ)
open Sharp (VecQ)
open Coord (Vec)

abbrev rangeIndex (L : Submodule ℝ (Vec m)) := Fin (finrank ℝ L)

def coords (L : Submodule ℝ (Vec m)) : L ≃ₗ[ℝ] (rangeIndex L → ℝ) :=
  (finBasis ℝ L).equivFun

def put (L : Submodule ℝ (Vec m)) (A : Submodule ℚ ℝ) :
    (rangeIndex L → A) →ₗ[ℚ] Vec m :=
  (L.subtype.comp (coords L).symm.toLinearMap).restrictScalars ℚ |>.comp
    (LinearMap.pi fun i => A.subtype.comp (LinearMap.proj i))

lemma put_apply (L : Submodule ℝ (Vec m)) (A : Submodule ℚ ℝ) (x : rangeIndex L → A) :
    put L A x = ((coords L).symm (fun i => (x i).val)).val := rfl

def pack (L : Submodule ℝ (Vec m)) (A : Submodule ℚ ℝ) := (put L A).range

instance pack_finite (L : Submodule ℝ (Vec m)) (A : Submodule ℚ ℝ) [FiniteDimensional ℚ A] :
    FiniteDimensional ℚ (pack L A) := (put L A).finiteDimensional_range

lemma pack_dim (L : Submodule ℝ (Vec m)) (A : Submodule ℚ ℝ) [FiniteDimensional ℚ A] :
    finrank ℚ (pack L A) = finrank ℝ L * finrank ℚ A := by
  have hi : Function.Injective (put L A) := by
    intro x y he
    have h : (fun i => (x i).val) = fun i => (y i).val :=
      (coords L).symm.injective (Subtype.ext he)
    exact funext fun i => Subtype.ext (congrFun h i)
  rw [pack,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype]
  simp [rangeIndex]

lemma pack_iff (L : Submodule ℝ (Vec m)) (A : Submodule ℚ ℝ) (x : Vec m) :
    x ∈ pack L A ↔ ∃ hx : x ∈ L, ∀ i, coords L ⟨x,hx⟩ i ∈ A := by
  constructor
  · rintro ⟨u,rfl⟩
    let v := (coords L).symm (fun i => (u i).val)
    refine ⟨v.property,?_⟩
    change ∀ i, coords L v i ∈ A
    rw [show coords L v = _ from (coords L).apply_symm_apply _]
    exact fun i => (u i).property
  rintro ⟨hx,h⟩
  refine ⟨fun i => ⟨_,h i⟩,?_⟩
  rw [put_apply,(coords L).symm_apply_apply]

def transition {S L : Submodule ℝ (Vec m)} (h : S ≤ L) :
    Matrix (rangeIndex L) (rangeIndex S) ℝ :=
  LinearMap.toMatrix' ((coords L).toLinearMap.comp
    ((Submodule.inclusion h).comp (coords S).symm.toLinearMap))

lemma pack_le {S L : Submodule ℝ (Vec m)} (h : S ≤ L) {A B : Submodule ℚ ℝ}
    (hh : ∀ i j, ∀ z ∈ A, transition h i j * z ∈ B) :
    pack S A ≤ pack L B := by
  intro x hx
  obtain ⟨hs,hA⟩ := (pack_iff S A x).mp hx
  refine (pack_iff L B x).mpr ⟨h hs,?_⟩
  let y := coords S ⟨x,hs⟩
  have he : transition h *ᵥ y = coords L ⟨x,h hs⟩ := by
    rw [transition,LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,y,LinearEquiv.symm_apply_apply]
    rfl
  rw [← he]
  intro i
  rw [Matrix.mulVec_apply,dotProduct]
  exact B.sum_mem fun j _ => hh i j _ (hA j)

lemma pack_compare (L : Submodule ℝ (Vec m)) (U : ι → Submodule ℚ (VecQ m)) :
    ∃ A B : Submodule ℚ ℝ, FiniteDimensional ℚ A ∧ FiniteDimensional ℚ B ∧
      1 ≤ finrank ℚ A ∧ (finrank ℚ B:ℝ) ≤ 3/2 * finrank ℚ A ∧
      ∀ i, pack (L ⊓ realSpace (U i)) A ≤ pack L B ⊓ restrict (U i) := by
  let V := fun i => L ⊓ realSpace (U i)
  let h : ∀ i, V i ≤ L := fun _ => inf_le_left
  let c : (Σ i, rangeIndex L × rangeIndex (V i)) → ℝ :=
    fun p => transition (h p.1) p.2.1 p.2.2
  obtain ⟨A,B,hA,hB,h₁,h₂,hc⟩ := scalars c
  refine ⟨A,B,hA,hB,h₁,h₂,fun i => le_inf (pack_le (h i) (fun j k => hc ⟨i,j,k⟩)) ?_⟩
  intro x hx
  obtain ⟨hx,_⟩ := (pack_iff _ _ x).mp hx
  exact hx.2

#print axioms pack_dim
#print axioms pack_compare
end Cyclic.Orders.Drop
end
