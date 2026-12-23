import SharpCoordExt
import SharpGowersTwistCube
import SharpShortCharacters

/-! Fourier theory on the abelian extension. The graph lattice in its
dual is given by the transpose of the original integer matrix. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory Coord UnitAddTorus
open scoped Matrix ComplexConjugate
set_option autoImplicit false
variable {m d : ℕ}

abbrev Dual (M : Matrix (Fin m) (Fin d) ℤ) := Ext Mᵀ

def pair (M : Matrix (Fin m) (Fin d) ℤ) (a : Vec d) (l : Z m) (θ : Vec m) (k : Z d) : ℝ :=
  Twist.dot k a + Twist.dot l θ - ((M.map fun z => (z:ℝ)) *ᵥ a) ⬝ᵥ θ

variable {M : Matrix (Fin m) (Fin d) ℤ}

def char (ξ : Dual M) (x : Ext M) : ℂ :=
  Gowers.e (pair M (rep x.base) x.label (rep ξ.base) ξ.label)

def hat (f : Ext M → ℂ) (ξ : Dual M) : ℂ := ∫ x, f x * conj (char ξ x) ∂μ M

def delta (h : Ext M) (f : Ext M → ℂ) (x : Ext M) : ℂ := f x * conj (f (x+h))

def autocorr (f : Ext M → ℂ) (h : Ext M) : ℂ := ∫ x, conj (f x) * f (x+h) ∂μ M

@[simp] lemma norm_char (ξ : Dual M) (x : Ext M) : ‖char ξ x‖ = 1 := Twist.phase_norm _

lemma pair_swap (M : Matrix (Fin m) (Fin d) ℤ) (a : Vec d) (l : Z m) (θ : Vec m) (k : Z d) :
    pair M a l θ k = pair Mᵀ θ k a l := by
  rw [pair,pair,Matrix.transpose_map,Matrix.mulVec_transpose,add_comm,
    dotProduct_comm _ θ,Matrix.dotProduct_mulVec]

lemma pair_add (M : Matrix (Fin m) (Fin d) ℤ) (a b : Vec d) (l n : Z m) (θ : Vec m) (k : Z d) :
    pair M (a+b) (l+n) θ k = pair M a l θ k + pair M b n θ k := by
  rw [pair,pair,pair,Twist.dot_add,Twist.dot_sum,Matrix.mulVec_add,add_dotProduct]
  ring

lemma pair_add_left (M : Matrix (Fin m) (Fin d) ℤ) (a : Vec d) (l : Z m)
    (θ φ : Vec m) (k j : Z d) :
    pair M a l (θ+φ) (k+j) = pair M a l θ k + pair M a l φ j := by
  rw [pair_swap,pair_add,pair_swap M a l θ,pair_swap M a l φ]

lemma pair_graph (M : Matrix (Fin m) (Fin d) ℤ) (n : Z d) (θ : Vec m) (k : Z d) :
    pair M (Twist.castZ n) (M *ᵥ n) θ k = (↑(∑ i, k i * n i) : ℝ) := by
  have he : (M.map fun z => (z:ℝ)) *ᵥ Twist.castZ n = Twist.castZ (M *ᵥ n) :=
    funext fun i => ((Int.castRingHom ℝ).map_mulVec M n i).symm
  rw [pair,Twist.dot_cast,he]
  exact add_sub_cancel_right _ _

lemma pair_periodic (M : Matrix (Fin m) (Fin d) ℤ) (θ : Vec m) (k : Z d) :
    Periodic M (fun x => Gowers.e (pair M x.1 x.2 θ k)) := by
  intro a l n
  change Gowers.e (pair M (a+Twist.castZ n) (l+M *ᵥ n) θ k) = _
  rw [pair_add,pair_graph,Gowers.e_int]

theorem char_lift (M : Matrix (Fin m) (Fin d) ℤ) (a : Vec d) (l : Z m) (θ : Vec m) (k : Z d) :
    char (lift Mᵀ (θ,k)) (lift M (a,l)) = Gowers.e (pair M a l θ k) := by
  let y := sectionRep (lift Mᵀ (θ,k))
  have hx := (pair_periodic M y.1 y.2).section_lift (a,l)
  have hy := (pair_periodic Mᵀ a l).section_lift (θ,k)
  refine hx.trans ?_
  change Gowers.e (pair M a l y.1 y.2) = _
  rw [pair_swap,pair_swap M a l θ]
  exact hy

#print axioms pair_graph
#print axioms char_lift
end Cyclic.Sharp.Ext
