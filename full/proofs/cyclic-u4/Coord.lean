import CoordTarget
import CoordBracket

/-!
# Explicit nilmanifold target for the cyclic inverse theorem

`Target D η f` uses only coordinates. The results below realize it with an
actual Lie group and a Lipschitz function on its compact quotient, and check
both the group and Lie algebra bounds using the same ordered generators.
-/
noncomputable section
namespace Cyclic.Coord
open scoped ContDiff Manifold BigOperators NNReal commutatorElement
set_option autoImplicit false
variable {d N D : ℕ}

namespace Model
variable (G : Model d)

def generator (i : Fin d) : Multiplicative ℝ →* G.Point where
  toFun t := G.ofVec (axis i t.toAdd)
  map_one' := by change G.ofVec (axis i 0) = G.ofVec 0; rw [axis_zero]
  map_mul' x y := congrArg G.ofVec (G.mul_axis i x.toAdd y.toAdd).symm

lemma generator_deriv (i : Fin d) :
    HasDerivAt (fun t : ℝ => G.ofVec.symm (G.generator i (Multiplicative.ofAdd t)))
      (show Vec d from G.basis i) 0 := by
  rw [basis_eq]
  exact axis_deriv i

lemma generator_adapted (x : Vec d) (j : ℕ) :
    G.ofVec x ∈ G.filtration j ↔
      ∀ i, G.w i < j → G.basis.repr (show G.Algebra from x) i = 0 := Iff.rfl

lemma presentation_iff (M : ℕ) : G.PresentationHeight M ↔
    ∀ i j k, ∃ n : ℤ, G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd 1),
      G.generator j (Multiplicative.ofAdd 1)⁆ k = n ∧ |(n : ℝ)| ≤ M := by
  have he (i j : Fin d) : G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd 1),
      G.generator j (Multiplicative.ofAdd 1)⁆ = G.comm (axis i 1) (axis j 1) :=
    congrArg G.ofVec.symm (G.comm_eq (axis i 1) (axis j 1)).symm
  simp only [he]
  constructor
  · intro h i j k
    obtain ⟨n,hn⟩ := G.comm_integral i j k
    exact ⟨n,hn,by rw [← hn]; exact h i j k⟩
  · intro h i j k
    obtain ⟨_,hn,hm⟩ := h i j k
    rwa [hn]

lemma dim_eq : Module.finrank ℝ G.Algebra = d := by
  rw [Module.finrank_eq_card_basis G.basis,Fintype.card_fin]

end Model

theorem Target.realize [NeZero N] {η : ℝ} {f : ZMod N → ℂ} (h : Target D η f) :
    ∃ d ≤ D, ∃ G : Model d,
      (Module.finrank ℝ G.Algebra = d) ∧ Group.nilpotencyClass G.Point ≤ 3 ∧
      (∀ i j k, Model.RatHeight 2 (G.basis.repr ⁅G.basis i,G.basis j⁆ k)) ∧
      (∀ i j k, ∃ n : ℤ, G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd 1),
        G.generator j (Multiplicative.ofAdd 1)⁆ k = n ∧ |(n : ℝ)| ≤ 2) ∧
      ∃ g : G.Point, g ^ N ∈ G.lattice ∧
      ∃ F : G.Space → ℂ, ∃ A L : ℝ≥0, A+L ≤ 1 ∧
        (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧
        η ≤ ‖𝔼 n, f n * F (QuotientGroup.mk (g ^ n.val))‖ := by
  obtain ⟨d,hd,G,hr,hp,hf⟩ := h.quotient
  refine ⟨d,hd,G,G.dim_eq,G.class_le,(G.rationality_iff 2).mp hr,?_,hf⟩
  simpa using (G.presentation_iff 2).mp hp

#print axioms Model.generator_deriv
#print axioms Model.generator_adapted
#print axioms Model.presentation_iff
#print axioms Model.rationality_iff
#print axioms Target.realize
end Cyclic.Coord
