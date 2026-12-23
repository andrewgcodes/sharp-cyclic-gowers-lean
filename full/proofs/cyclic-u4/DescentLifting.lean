import DescentBlock

/-! Local polynomial representatives modulo integers on all Boolean cubes.
Adjoining one direction integrates a representative of the corresponding
first difference. This avoids any need for a global fundamental domain. -/
noncomputable section
namespace Cyclic.Descent
open Coord Finset Partners.Strip Cube
set_option autoImplicit false

variable {U : Type} [AddCommGroup U] {a k : ℕ}

def Lifts (k : ℕ) (r : Vertex a → ℚ) : Prop :=
  ∃ f, Poly k f ∧ ∀ u, Whole (r u - f u)

def partialPoint (x : U) (h : Fin a → U) (s u : Vertex a) :=
  x + ∑ i ∈ s, if i ∈ u then h i else 0

lemma lift_step (q : U → ℚ) (x : U) (h : Fin a → U)
    (D : ∀ (i : Fin a) (s : Vertex a),
      Lifts k (fun u => Cube.deriv q (h i) (partialPoint x h s u)))
    (s : Vertex a) : Lifts (k+1) (fun u => q (partialPoint x h s u)) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => q x,Poly.const _,fun u => by simpa [partialPoint] using Whole.zero⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := D i s
    refine ⟨_,hf.add (hg.mul (.indicator i)),?_⟩
    intro u
    dsimp only
    by_cases hu : i ∈ u
    · have ep : partialPoint x h (insert i s) u = partialPoint x h s u + h i := by
        simp only [partialPoint,sum_insert hi,if_pos hu]
        abel
      rw [ep,if_pos hu,mul_one]
      convert (ef u).add (eg u) using 1
      simp only [Cube.deriv]
      abel
    · have ep : partialPoint x h (insert i s) u = partialPoint x h s u := by
        simp only [partialPoint,sum_insert hi,if_neg hu,zero_add]
      rw [ep,if_neg hu,mul_zero,add_zero]
      exact ef u

def LinearMod (q : U → ℚ) : Prop := ∀ x b c, Whole (plane q x b c)
def QuadraticMod (q : U → ℚ) : Prop := ∀ u, Whole (delta q u)

variable {q : U → ℚ}

lemma LinearMod.constant (h : LinearMod q) (x y b : U) :
    Whole (Cube.deriv q b y - Cube.deriv q b x) := by
  have hh := h x (y-x) b
  unfold plane at hh
  rw [add_sub_cancel] at hh
  convert hh using 1
  unfold Cube.deriv
  abel

lemma LinearMod.partial_lifts (hq : LinearMod q) (x : U) (h : Fin a → U)
    (s : Vertex a) : Lifts 1 (fun u => q (partialPoint x h s u)) := by
  apply lift_step
  intro i t
  exact ⟨fun _ => Cube.deriv q (h i) x,Poly.const _,fun _ => hq.constant x _ _⟩

lemma partial_full (x : U) (h : Fin a → U) (u : Vertex a) :
    partialPoint x h univ u = affine x h u := by
  simp only [partialPoint,affine,sum_ite_mem,univ_inter]

lemma LinearMod.lifts (hq : LinearMod q) (x : U) (h : Fin a → U) :
    Lifts 1 (fun u => q (affine x h u)) := by
  simpa only [partial_full] using hq.partial_lifts x h univ

lemma QuadraticMod.linear (hq : QuadraticMod q) (b : U) : LinearMod (Cube.deriv q b) := by
  intro x y z
  simpa only [delta_deriv,neg_neg] using (hq (x,b,y,z)).neg

theorem QuadraticMod.lifts (hq : QuadraticMod q) (x : U) (h : Fin a → U) :
    Lifts 2 (fun u => q (affine x h u)) := by
  simpa only [partial_full] using
    lift_step (k := 1) q x h (fun i => (hq.linear (h i)).partial_lifts x h) univ

#print axioms LinearMod.lifts
#print axioms QuadraticMod.lifts

end Cyclic.Descent
