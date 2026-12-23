import SharpDenomVerticalJacobi
import SharpNetworkProjectionRank

/-! The integer matrix of the horizontal action for a fixed top
character. Its rank is the codimension of the connected real kernel. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


open scoped Matrix

def realZ {m : ℕ} (v : Z m) : Vec m := fun i => v i

theorem integral_realZ {m : ℕ} (v : Z m) : integral (realZ v) :=
  fun i => ⟨v i,rfl⟩

theorem integral_unit {m : ℕ} (i : Fin m) : integral (axis i 1) := by
  simpa using axis_int i 1

theorem pairing_whole {m : ℕ} (χ : Z m) {x : Vec m} (hx : integral x) :
    ∃ b : ℤ, pairing χ x = (b:ℝ) := by
  choose z hz using hx
  exact ⟨∑ i, χ i*z i,by simp [pairing,hz]⟩

theorem D_entry (i : Fin (count G 1)) (j : Fin (count G 2)) :
    integral (D G (axis i 1) (axis j 1)) :=
  D_integral G (integral_unit _) (integral_unit _)

variable (χ : Z (count G 3))

def M : Matrix (Fin (count G 2)) (Fin (count G 1)) ℤ :=
  Matrix.of fun j i => (pairing_whole χ (D_entry G i j)).choose

theorem M_entry (j : Fin (count G 2)) (i : Fin (count G 1)) :
    (M G χ j i : ℝ) = pairing χ (D G (axis i 1) (axis j 1)) :=
  (pairing_whole χ (D_entry G i j)).choose_spec.symm

def actionVec : Horiz G →ₗ[ℝ] Middle G :=
  LinearMap.pi fun j => (action G χ).flip (axis j 1)

theorem unit_expansion {m : ℕ} (x : Vec m) : ∑ i, x i • axis i 1 = x := by
  funext i
  simp [Finset.sum_apply,axis,mul_ite]

theorem M_matrix :
    (M G χ).map (fun z => (z:ℝ)) = LinearMap.toMatrix' (actionVec G χ) := by
  ext j i
  have h : (Pi.single i 1 : Horiz G) = axis i 1 := by ext; simp [axis,Pi.single_apply]
  rw [Matrix.map_apply,M_entry,LinearMap.toMatrix'_apply,h,← action_apply]
  rfl

theorem M_pair_real (a : Horiz G) (x : Middle G) :
    ((M G χ).map (fun z => (z:ℝ)) *ᵥ a) ⬝ᵥ x = pairing χ (D G a x) := by
  rw [M_matrix,LinearMap.toMatrix'_mulVec,← action_apply]
  conv_rhs => arg 2; rw [← unit_expansion x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem M_pair (n : Z (count G 1)) (x : Middle G) :
    pairing (M G χ *ᵥ n) x = pairing χ (D G (realZ n) x) := by
  rw [← M_pair_real]
  change (∑ i, (↑((M G χ *ᵥ n) i):ℝ) * x i) = _
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : ℝ => t*x i) ((Int.castRingHom ℝ).map_mulVec (M G χ) n i)

theorem kernel_eq :
    kernel G χ = ((M G χ).map (fun z => (z:ℝ))).mulVecLin.ker := by
  ext a
  rw [mem_kernel,LinearMap.mem_ker,Matrix.mulVecLin_apply]
  constructor
  · intro h
    rw [M_matrix,LinearMap.toMatrix'_mulVec]
    funext i
    exact (action_apply G χ a (axis i 1)).trans (h _)
  · intro h x
    rw [← M_pair_real,h,zero_dotProduct]

theorem kernel_codim :
    Module.finrank ℝ (Horiz G ⧸ kernel G χ) = (M G χ).rank := by
  rw [kernel_eq,← Ext.rank_real (M G χ)]
  exact (LinearMap.quotKerEquivRange _).finrank_eq

theorem M_annihilates (n : Z (count G 1)) {a b : Horiz G}
    (ha : a ∈ kernel G χ) (hb : b ∈ kernel G χ) :
    pairing (M G χ *ᵥ n) (B G a b) = 0 := by
  rw [M_pair]
  exact jacobi_kernel G χ _ ha hb

#print axioms M_pair
#print axioms kernel_codim
#print axioms M_annihilates
end Cyclic.Sharp.Vertical
end
