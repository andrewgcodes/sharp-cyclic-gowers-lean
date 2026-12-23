import SharpNetworkSplitInt

/-! Extend the integral equivalence to the real covers. All identities are
proved first on the lattice and extended using the standard coordinate basis. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical Pointwise BigOperators Matrix
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

namespace Split
variable (u : Split M)

abbrev RealSpace (d : ℕ) := Fin d → ℝ

def cast (x : Z d) : RealSpace d := fun i => x i

lemma cast_add (x y : Z d) : cast (x+y) = cast x + cast y :=
  funext fun _ => Int.cast_add _ _

@[simp] lemma cast_zero : cast (0 : Z d) = 0 := by funext i; simp [cast]

def extend (L : Z d →ₗ[ℤ] Z m) : RealSpace d →ₗ[ℝ] RealSpace m :=
  ((LinearMap.toMatrix' L).map (fun n => (n:ℝ))).mulVecLin

lemma extend_cast (L : Z d →ₗ[ℤ] Z m) (x : Z d) : extend L (cast x) = cast (L x) := by
  change (LinearMap.toMatrix' L).map (fun n => (n:ℝ)) *ᵥ cast x = cast (L x)
  have h := fun i => (Int.castRingHom ℝ).map_mulVec (LinearMap.toMatrix' L) x i
  rw [LinearMap.toMatrix'_mulVec] at h
  exact funext fun i => (h i).symm

lemma lattice_unique {V : Type} [AddCommGroup V] [Module ℝ V]
    {f g : RealSpace d →ₗ[ℝ] V} (h : ∀ x, f (cast x) = g (cast x)) : f = g := by
  apply LinearMap.pi_ext
  intro i r
  have he : (Pi.single i r : RealSpace d) = r • cast (Pi.single i 1) := by
    funext j
    by_cases hij : j = i <;> simp [cast,hij]
  rw [he,map_smul,map_smul,h]

def forward : RealSpace d →ₗ[ℝ] RealSpace M.rank × RealSpace (d-M.rank) :=
  (extend ((LinearMap.fst ℤ _ _).comp u.intEquiv.toLinearMap)).prod
    (extend ((LinearMap.snd ℤ _ _).comp u.intEquiv.toLinearMap))

def backward : RealSpace M.rank × RealSpace (d-M.rank) →ₗ[ℝ] RealSpace d :=
  (extend (u.intEquiv.symm.toLinearMap.comp (LinearMap.inl ℤ _ _))).coprod
    (extend (u.intEquiv.symm.toLinearMap.comp (LinearMap.inr ℤ _ _)))

lemma forward_cast (x : Z d) :
    u.forward (cast x) = (cast (u.intEquiv x).1,cast (u.intEquiv x).2) :=
  Prod.ext (extend_cast _ _) (extend_cast _ _)

lemma backward_cast (a : Z M.rank) (b : Z (d-M.rank)) :
    u.backward (cast a, cast b) = cast (u.intEquiv.symm (a,b)) := by
  rw [backward,LinearMap.coprod_apply,extend_cast,extend_cast,← cast_add]
  change cast (u.intEquiv.symm (a,0) + u.intEquiv.symm (0,b)) = _
  rw [← map_add]
  simp

lemma forward_backward : u.forward.comp u.backward = LinearMap.id := by
  have h (a : Z M.rank) (b : Z (d-M.rank)) :
      u.forward (u.backward (cast a,cast b)) = (cast a,cast b) := by
    rw [backward_cast,forward_cast,u.intEquiv.apply_symm_apply]
  apply LinearMap.prod_ext
  · apply lattice_unique
    intro x
    simpa only [cast_zero] using! h x 0
  · apply lattice_unique
    intro x
    simpa only [cast_zero] using! h 0 x

lemma backward_forward : u.backward.comp u.forward = LinearMap.id := by
  apply lattice_unique
  intro x
  rw [LinearMap.comp_apply,forward_cast,backward_cast,u.intEquiv.symm_apply_apply]
  rfl

def realEquiv : RealSpace d ≃ₗ[ℝ] RealSpace M.rank × RealSpace (d-M.rank) :=
  LinearEquiv.ofLinearMap u.forward u.backward u.forward_backward u.backward_forward

lemma real_cast (x : Z d) :
    u.realEquiv (cast x) = (cast (u.intEquiv x).1,cast (u.intEquiv x).2) := u.forward_cast x

lemma real_cast_symm (a : Z M.rank) (b : Z (d-M.rank)) :
    u.realEquiv.symm (cast a,cast b) = cast (u.intEquiv.symm (a,b)) := u.backward_cast a b

lemma matrix_cast (M : Matrix (Fin m) (Fin d) ℤ) (x : Z d) :
    (M.map (fun n => (n:ℝ))) *ᵥ cast x = cast (M *ᵥ x) :=
  funext fun i => ((Int.castRingHom ℝ).map_mulVec M x i).symm

theorem real_factor (x : RealSpace d) :
    M.map (fun n => (n:ℝ)) *ᵥ x =
      u.active.map (fun n => (n:ℝ)) *ᵥ (u.realEquiv x).1 := by
  let A := (M.map (fun n => (n:ℝ))).mulVecLin
  let D := (u.active.map (fun n => (n:ℝ))).mulVecLin
  have he : A = D.comp ((LinearMap.fst ℝ _ _).comp u.realEquiv.toLinearMap) := by
    apply lattice_unique
    intro z
    change M.map (fun n => (n:ℝ)) *ᵥ cast z =
      u.active.map (fun n => (n:ℝ)) *ᵥ (u.realEquiv (cast z)).1
    rw [real_cast,matrix_cast,matrix_cast,factor]
  exact LinearMap.congr_fun he x

theorem real_kernel (v : RealSpace (d-M.rank)) :
    M.map (fun n => (n:ℝ)) *ᵥ u.realEquiv.symm (0,v) = 0 := by
  rw [real_factor u,u.realEquiv.apply_symm_apply]
  exact Matrix.mulVec_zero _

#print axioms realEquiv
#print axioms real_factor
#print axioms real_kernel

end Split
end Cyclic.Sharp
end
