import SharpShortCharacters
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module

/-! Factoring a finite trigonometric polynomial through independent
characters. A basis is chosen in the integral span, so no division of
characters or choice of roots is needed. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open UnitAddTorus Finset Module
open scoped Classical
set_option autoImplicit false

variable {d e : ℕ}

def coord (v : Fin e → Z d) (x : Torus d) : Torus e :=
  fun i => ∑ j, v i j • x j

def cast (d : ℕ) : Z d →ₗ[ℤ] VecQ d :=
  (AddMonoidHom.mk' rat (fun x y => funext fun i => Int.cast_add (x i) (y i))).toIntLinearMap

lemma cast_injective (d : ℕ) : Function.Injective (cast d) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i : (x i:ℚ) = (y i:ℚ))

/-- An integer lattice presentation of the frequencies in W. -/
theorem coordinates (W : Finset (Z d)) :
    ∃ e ≤ rank W, ∃ (v : Fin e → Z d) (u : Z d → Z e),
      LinearIndependent ℚ (fun i => rat (v i)) ∧
      ∀ k ∈ W, (∑ i, u k i • v i) = k := by
  let M := Submodule.span ℤ (W : Set (Z d))
  let e := finrank ℤ M
  let b := Module.finBasis ℤ M
  let v : Fin e → Z d := fun i => (b i).val
  let L := (cast d).comp M.subtype
  have hL : Function.Injective L := (cast_injective d).comp Subtype.val_injective
  have hi : LinearIndependent ℚ (fun i => rat (v i)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL))
  have hc : Submodule.span ℚ (Set.range (fun i => rat (v i))) ≤
      Submodule.span ℚ (rat '' (W : Set (Z d))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : cast d (v i) ∈ M.map (cast d) := Submodule.mem_map.mpr ⟨v i,(b i).property,rfl⟩
    unfold M at he
    rw [Submodule.map_span] at he
    exact Submodule.span_le_restrictScalars ℤ ℚ _ he
  have hd : e ≤ rank W := by
    have hl := Submodule.finrank_mono hc
    rw [finrank_span_eq_card hi,Fintype.card_fin] at hl
    exact hl
  let u (k : Z d) : Z e := if h : k ∈ W then
      fun i => b.repr ⟨k,Submodule.subset_span h⟩ i else 0
  refine ⟨e,hd,v,u,hi,?_⟩
  intro k hk
  let x : M := ⟨k,Submodule.subset_span hk⟩
  have he := congrArg M.subtype (b.sum_repr x)
  rw [map_sum] at he
  simp only [map_smul] at he
  simp only [u,dif_pos hk]
  exact he

lemma character_dot (x : Torus d) (k : Z d) :
    mFourier k x = (AddCircle.toCircle (∑ i, k i • x i) : ℂ) := by
  suffices h : ∀ S : Finset (Fin d),
      (∏ i ∈ S, (fourier (k i) (x i) : ℂ)) =
        (AddCircle.toCircle (∑ i ∈ S, k i • x i) : ℂ) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,AddCircle.toCircle_add,Circle.coe_mul,fourier_apply,ih]

lemma coord_character (v : Fin e → Z d) (m : Z e) (x : Torus d) :
    mFourier m (coord v x) = mFourier (∑ i, m i • v i) x := by
  rw [character_dot,character_dot]
  simp only [coord,Finset.sum_apply,Pi.smul_apply,Finset.sum_smul,Finset.smul_sum,
    smul_smul,zsmul_eq_mul (α := ℤ),Int.cast_id]
  rw [sum_comm]

def reduce (W : Finset (Z d)) (c : Poly d) (u : Z d → Z e) (y : Torus e) :=
  ∑ k ∈ W, c k * mFourier (u k) y

lemma reduce_eq (W : Finset (Z d)) (c : Poly d) (v : Fin e → Z d) (u : Z d → Z e)
    (hu : ∀ k ∈ W, (∑ i, u k i • v i) = k) (x : Torus d) :
    reduce W c u (coord v x) = trig W c x := by
  apply sum_congr rfl
  intro k hk
  rw [coord_character,hu k hk]

#print axioms coordinates
#print axioms reduce_eq

end Cyclic.Sharp.Readout
