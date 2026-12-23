import SharpDenomGaugeObstruction

/-! Scalar extension for rational coordinate maps and subspaces. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))

open Module
variable {m k : ℕ}

def extendQ (f : VecQ m →ₗ[ℚ] VecQ k) : Vec m →ₗ[ℝ] Vec k :=
  ((LinearMap.toMatrix' f).map (fun a => (a:ℝ))).mulVecLin

theorem extendQ_apply (f : VecQ m →ₗ[ℚ] VecQ k) (x : VecQ m) :
    extendQ f (realQ x) = realQ (f x) := by
  funext i
  have he := (Rat.castHom ℝ).map_mulVec (LinearMap.toMatrix' f) x i
  rw [LinearMap.toMatrix'_mulVec] at he
  exact he.symm

theorem realQ_unit (i : Fin m) : realQ (Pi.single i 1) = axis i 1 := by
  ext j
  by_cases h : j = i <;> simp [axis,realQ,h]

theorem realQ_sub (x y : VecQ m) : realQ (x-y) = realQ x - realQ y := by
  ext i
  simp [realQ]

theorem realQ_zero (m : ℕ) : realQ (0 : VecQ m) = 0 := by ext; simp [realQ]

theorem of_rational_eq {f g : Vec m →ₗ[ℝ] Vec k}
    (h : ∀ x : VecQ m, f (realQ x) = g (realQ x)) : f = g := by
  have he (i : Fin m) := h (Pi.single i 1)
  simp only [realQ_unit] at he
  apply LinearMap.ext
  intro x
  rw [← unit_expansion x]
  simp only [map_sum,map_smul,he]

theorem extendQ_right {f : VecQ m →ₗ[ℚ] VecQ k} {g : VecQ k →ₗ[ℚ] VecQ m}
    (h : ∀ y, f (g y) = y) (y : Vec k) : extendQ f (extendQ g y) = y := by
  have he : (extendQ f).comp (extendQ g) = LinearMap.id := by
    apply of_rational_eq
    intro x
    rw [LinearMap.comp_apply,extendQ_apply,extendQ_apply,h,LinearMap.id_apply]
  exact LinearMap.congr_fun he y

theorem realSpace_mem {T : Submodule ℚ (VecQ m)} {x : VecQ m} (hx : x ∈ T) :
    realQ x ∈ realSpace T := Submodule.subset_span (Set.mem_image_of_mem _ hx)

theorem realSpace_le {T : Submodule ℚ (VecQ m)} {W : Submodule ℝ (Vec m)}
    (h : ∀ x ∈ T, realQ x ∈ W) : realSpace T ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h _ hx

theorem realSpace_mono {T U : Submodule ℚ (VecQ m)} (h : T ≤ U) : realSpace T ≤ realSpace U :=
  realSpace_le (fun _ hx => realSpace_mem (h hx))

theorem realSpace_top (m : ℕ) : realSpace (⊤ : Submodule ℚ (VecQ m)) = ⊤ := by
  apply top_unique
  intro x _
  rw [← unit_expansion x]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [← realQ_unit]
  exact realSpace_mem (Submodule.mem_top)

theorem extendQ_range (f : VecQ m →ₗ[ℚ] VecQ k) :
    (extendQ f).range = realSpace f.range := by
  apply le_antisymm
  · rw [← Submodule.map_top,← realSpace_top m,Submodule.map_le_iff_le_comap]
    apply realSpace_le
    intro x _
    rw [Submodule.mem_comap,extendQ_apply]
    exact realSpace_mem (LinearMap.mem_range_self _ _)
  · apply realSpace_le
    rintro _ ⟨x,rfl⟩
    exact ⟨realQ x,extendQ_apply _ _⟩

theorem realSpace_finrank (T : Submodule ℚ (VecQ m)) :
    finrank ℝ (realSpace T) = finrank ℚ T := by
  let e := (Module.finBasis ℚ T).equivFun
  let f := T.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective f := T.subtype_injective.comp e.symm.injective
  have hh : f.range = T := by
    rw [show f = T.subtype.comp e.symm.toLinearMap from rfl,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e.symm.surjective,Submodule.map_top,Submodule.range_subtype]
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hl : Function.LeftInverse (extendQ g) (extendQ f) :=
    extendQ_right (fun x => LinearMap.congr_fun hg x)
  have ht := LinearMap.finrank_range_of_inj hl.injective
  rw [extendQ_range,hh] at ht
  exact ht.trans (Module.finrank_fin_fun ℝ)

theorem kernel_realSpace : realSpace (Mrat G χ).ker = kernel G χ := by
  apply Submodule.eq_of_le_of_finrank_eq (realSpace_le fun a ha => (realQ_kernel G χ a).mpr ha)
  rw [realSpace_finrank,kernel_dimension]
  have hh := (Mrat G χ).ker.finrank_quotient_add_finrank
  rw [Mrat_codim] at hh
  have hd : finrank ℚ (VecQ (count G 1)) = count G 1 := Module.finrank_fin_fun ℚ
  omega

#print axioms realSpace_finrank
#print axioms kernel_realSpace
end Cyclic.Sharp.Vertical
end
