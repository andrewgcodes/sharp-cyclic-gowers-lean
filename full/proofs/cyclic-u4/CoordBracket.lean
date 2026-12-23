import CoordJet

/-!
# The mixed commutator derivative is the Lie bracket
Differentiate the identity [x,y] (y x) = x y twice at zero. The pure
second derivatives disappear because multiplication by zero is the identity.
The antisymmetric part of the mixed derivative of multiplication is exactly
the bracket of the left-invariant vector fields at the identity.
-/
noncomputable section
namespace Cyclic.Coord
open Jet
open scoped ContDiff Manifold
set_option autoImplicit false
variable {d : ℕ}

lemma axis_deriv (i : Fin d) : HasDerivAt (axis i) (axis i 1) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · simpa [axis,h] using hasDerivAt_id' (0 : ℝ)
  simpa [axis,h] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

@[simp] lemma axis_zero (i : Fin d) : axis i 0 = 0 := by ext; simp [axis]

lemma deriv_axis_eval {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) (j k : Fin d) :
    deriv (fun t => f (axis j t) k) 0 = D f 0 (axis j 1) k := by
  have h := (diff hf 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 (axis_deriv j) (axis_zero j).symm
  exact (hasDerivAt_pi.mp h k).deriv

namespace Model
variable (G : Model d)

def M (p : Vec d × Vec d) := G.mul p.1 p.2
def Rev (p : Vec d × Vec d) := G.mul p.2 p.1
def Comm (p : Vec d × Vec d) := G.comm p.1 p.2

lemma smooth_M : ContDiff ℝ ∞ G.M := G.smooth_mul
lemma smooth_rev : ContDiff ℝ ∞ G.Rev := G.smooth_mul.comp (contDiff_snd.prodMk contDiff_fst)
lemma smooth_comm : ContDiff ℝ ∞ G.Comm :=
  G.smooth_M.comp (G.smooth_M.prodMk (G.smooth_inv.comp G.smooth_rev))

lemma D_mul (u v : Vec d) : D G.M 0 (u,v) = u+v := by
  have h₁ : D G.M 0 (u,0) = u := by
    exact (D_left G.M G.smooth_M 0 u 0).symm.trans
      (show D (fun z => G.M (z,0)) 0 u = u by simp [M]; exact D_id _ _)
  have h₂ : D G.M 0 (0,v) = v := by
    exact (D_right G.M G.smooth_M 0 0 v).symm.trans
      (show D (fun z => G.M (0,z)) 0 v = v by simp [M]; exact D_id _ _)
  rw [show (u,v) = (u,(0 : Vec d)) + (0,v) by simp, D, map_add]
  exact congrArg₂ (· + ·) h₁ h₂

lemma J_mul_right (u v : Vec d) : J G.M (0,u) (0,v) = 0 := by
  rw [← J_right _ G.smooth_M]
  have h : (fun z => G.M (0,z)) = id := funext G.zero_mul
  rw [h,J_id]

lemma J_rev (u v : Vec d) : J G.Rev (u,0) (0,v) = J G.M (v,0) (0,u) := by
  rw [← J_mixed _ G.smooth_rev]
  change D (fun x => D (fun y => G.M (y,x)) 0 v) 0 u = _
  simp only [D_left G.M G.smooth_M]
  rw [J_symm G.smooth_M]
  exact D_right (fun z => D G.M z (v,0)) (smooth_D G.smooth_M _) _ _ _

lemma J_comm (u v : Vec d) : J G.Comm (u,0) (0,v) =
    J G.M (u,0) (0,v) - J G.M (v,0) (0,u) := by
  let K := fun p => (G.Comm p,G.Rev p)
  have hK := G.smooth_comm.prodMk G.smooth_rev
  have h0 : K 0 = 0 := by simp [K,Comm,comm,Rev]
  have hid : G.M ∘ K = G.M := by
    ext p
    simp [K, M, Comm, comm, Rev]
  have dl : D K 0 (u,0) = (0,u) := by
    have e : (fun z => K (z,0)) = (fun z => ((0 : Vec d),z)) := by
      funext z
      simp [K,Comm,comm,Rev]
    have h := D_left K hK 0 u 0
    rw [e] at h
    exact h.symm.trans (by
      simpa using D_pair (contDiff_const (c := (0 : Vec d))) contDiff_id (0 : Vec d) u)
  have dr : D K 0 (0,v) = (0,v) := by
    have e : (fun z => K (0,z)) = (fun z => ((0 : Vec d),z)) := by
      funext z
      simp [K,Comm,comm,Rev]
    have h := D_right K hK 0 0 v
    rw [e] at h
    exact h.symm.trans (by
      simpa using D_pair (contDiff_const (c := (0 : Vec d))) contDiff_id (0 : Vec d) v)
  have h := J_comp (g := G.M) (f := K) G.smooth_M hK h0 (u,0) (0,v)
  rw [hid,dl,dr,G.J_mul_right,add_zero] at h
  have hj : J K (u,0) (0,v) = (J G.Comm (u,0) (0,v), J G.Rev (u,0) (0,v)) :=
    J_pair G.smooth_comm G.smooth_rev _ _
  rw [hj,G.D_mul,G.J_rev] at h
  exact eq_sub_iff_add_eq.mpr h.symm

lemma mixed_deriv {f : Vec d × Vec d → Vec d} (hf : ContDiff ℝ ∞ f) (i j k : Fin d) :
    deriv (fun t => deriv (fun s => f (axis i t,axis j s) k) 0) 0 =
      J f (axis i 1,0) (0,axis j 1) k := by
  have hs : ContDiff ℝ ∞ (fun x => D (fun y => f (x,y)) 0 (axis j 1)) := by
    simp only [D_right _ hf]
    exact (smooth_D hf _).comp (contDiff_id.prodMk contDiff_const)
  have hi (t : ℝ) : deriv (fun s => f (axis i t,axis j s) k) 0 =
      D (fun y => f (axis i t,y)) 0 (axis j 1) k :=
    deriv_axis_eval (f := fun y => f (axis i t,y))
      (hf.comp (contDiff_const.prodMk contDiff_id)) j k
  simp only [hi]
  rw [← J_mixed _ hf]
  exact deriv_axis_eval hs i k

lemma bracket_formula (i j k : Fin d) :
    G.bracket i j k = J G.M (axis i 1,0) (0,axis j 1) k - J G.M (axis j 1,0) (0,axis i 1) k := by
  have h := mixed_deriv G.smooth_comm i j k
  rw [G.J_comm] at h
  exact h

/-- Left-invariant vector field with value u at the identity. -/
def leftField (u x : Vec d) := D (G.mul x) 0 u

@[simp] lemma leftField_zero (u : Vec d) : G.leftField u 0 = u := by
  have e : G.mul 0 = id := funext G.zero_mul
  rw [leftField,e,D_id]

lemma bracket_field (i j k : Fin d) :
    G.bracket i j k = VectorField.lieBracket ℝ
      (G.leftField (axis i 1)) (G.leftField (axis j 1)) 0 k := by
  rw [bracket_formula,← J_mixed _ G.smooth_M,← J_mixed _ G.smooth_M,
    VectorField.lieBracket,G.leftField_zero,G.leftField_zero]
  rfl

abbrev Algebra := GroupLieAlgebra 𝓘(ℝ,Vec d) G.Point

def basis : Module.Basis (Fin d) ℝ G.Algebra := Pi.basisFun ℝ (Fin d)

lemma basis_eq (i : Fin d) : G.basis i = (show G.Algebra from axis i 1) := by
  change (Pi.basisFun ℝ (Fin d)) i = axis i 1
  rw [Pi.basisFun_apply]
  ext j
  by_cases h : j = i <;> simp [axis,h]

lemma invariant_eq (i : Fin d) :
    (fun x : Vec d => (show Vec d from mulInvariantVectorField (G.basis i) (G.ofVec x))) =
      G.leftField (axis i 1) := by
  funext x
  rw [G.basis_eq]
  exact congrArg (fun f : Vec d →L[ℝ] Vec d => f (axis i 1))
    (mfderiv_eq_fderiv (𝕜 := ℝ) (f := G.mul x) (x := 0))

/-- The precise structure coefficients in Mathlib's Lie algebra. -/
theorem bracket_eq_lie (i j k : Fin d) :
    G.bracket i j k = G.basis.repr ⁅G.basis i,G.basis j⁆ k := by
  rw [G.bracket_field,← G.invariant_eq,← G.invariant_eq,GroupLieAlgebra.bracket_def]
  let V := fun x : Vec d => (show Vec d from mulInvariantVectorField (G.basis i) (G.ofVec x))
  let W := fun x : Vec d => (show Vec d from mulInvariantVectorField (G.basis j) (G.ofVec x))
  change VectorField.lieBracket ℝ V W 0 k =
    VectorField.mlieBracket 𝓘(ℝ,Vec d) V W (0 : Vec d) k
  have he := VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := Vec d) (V := V) (W := W) (s := Set.univ)
  rw [VectorField.lieBracketWithin_univ] at he
  exact congrArg (fun U : Vec d → Vec d => U 0 k) he.symm

theorem rationality_iff (M : ℕ) : G.Rationality M ↔
    ∀ i j k, RatHeight M (G.basis.repr ⁅G.basis i,G.basis j⁆ k) := by
  simp only [Rationality,bracket_eq_lie]

lemma bracket_low (i j k : Fin d) (h : G.w k < G.w i + G.w j) :
    G.bracket i j k = 0 := by
  have e (t s : ℝ) : G.comm (axis i t) (axis j s) k = 0 :=
    G.level_comm (G.axis_level i t) (G.axis_level j s) k h
  simp [bracket,e]

#print axioms J_comm
#print axioms bracket_field
#print axioms bracket_eq_lie
#print axioms rationality_iff
end Model
end Cyclic.Coord
