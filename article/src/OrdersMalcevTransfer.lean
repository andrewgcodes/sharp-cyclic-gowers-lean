import OrdersMalcevCubes
import OrdersUnitsMalcevIntrinsic
import OrdersLowerExact

/-! Tests on external presentations. The transported segment
has the original dimension, height, degree and Lipschitz budgets. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open scoped commutatorElement NNReal Manifold ContDiff ComplexConjugate
set_option autoImplicit false
variable {d k M N : ℕ} {H : Type} [Group H] {L : ℝ≥0}

namespace Frame
variable (P : Frame d H)

def LieHeight (M : ℕ) : Prop :=
  ∀ i j k, Model.RatHeight M
    (deriv (fun s : ℝ => deriv (fun t : ℝ =>
      P.chart.symm ⁅P.axis i (Multiplicative.ofAdd s),P.axis j (Multiplicative.ofAdd t)⁆ k) 0) 0)

theorem lie_iff (M : ℕ) : P.LieHeight M ↔ (P.model P.law).Rationality M := by
  simp only [Model.Rationality,Model.bracket,P.comm_coordinates,LieHeight]

theorem height_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ,E) ∞ H]
    (hf : ContMDiff 𝓘(ℝ,Vec d) 𝓘(ℝ,E) ∞ P.chart)
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vec d) ∞ P.chart.symm) (M : ℕ) :
    P.LieHeight M ↔ ∃ b : Module.Basis (Fin d) ℝ (GroupLieAlgebra 𝓘(ℝ,E) H),
      (∀ i, b i = P.tangent i) ∧ ∀ i j k, Model.RatHeight M (b.repr ⁅b i,b j⁆ k) :=
  (P.lie_iff M).trans (P.intrinsic_rationality_iff hf hi M)

def Height (M : ℕ) := P.LieHeight M ∨ P.LeftHeight M ∨ P.RightHeight M

def Segment (g : ℤ → H) : Prop := integers.Poly P 0 g ∨ MapsCubes P.layer g

lemma curve_segment {g : ℤ → H} (hg : P.Segment g) :
    (P.model P.law).Curve (fun x => P.chart.symm (g x)) :=
  hg.elim (P.curve P.law) P.curve_of_cubes

lemma conjugate {F : H ⧸ P.lattice → ℂ} (h : P.PullLip L F) :
    P.PullLip L (fun x => conj (F x)) := by
  simpa only [PullLip, ← dist_eq_norm_sub, Complex.dist_conj_conj] using h

end Frame

def Test (d k M : ℕ) (L : ℝ≥0) (v : ℤ → ℂ) : Prop :=
  ∃ G : Model d, G.step ≤ k ∧ (G.Rationality M ∨ G.PresentationHeight M) ∧
    ∃ q : ℤ → Vec d, G.Curve q ∧ ∃ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) ∧
      (LipschitzWith L F ∨ G.WordLipschitz L F) ∧ ∀ n, F (G.project (q n)) = v n

namespace Frame
variable (P : Frame d H) (hk : P.step ≤ k)
    {F : H ⧸ P.lattice → ℂ} (hb : ∀ x, ‖F x‖ ≤ 1) (hl : P.PullLip L F)

include hk hb hl in
private theorem transport_direct (h : (P.model P.law).Rationality M ∨
    (P.model P.law).PresentationHeight M) {g : ℤ → H} (hg : P.Segment g) :
    Test d k M L (fun n => F (QuotientGroup.mk (g n))) :=
  ⟨P.model P.law,hk,h,_,P.curve_segment hg,_,P.pull_bound P.law F hb,
    P.pull_lip P.law F hl,fun n => P.pull_label P.law F (g n)⟩

include hk hb hl in
theorem transport_segment (h : P.Height M) {g : ℤ → H} (hg : P.Segment g) :
    Test d k M L (fun n => F (QuotientGroup.mk (g n))) := by
  rcases h with hr|ha|ha
  · exact P.transport_direct hk hb hl (.inl ((P.lie_iff M).mp hr)) hg
  · exact P.transport_direct hk hb hl (.inr ((P.left_iff M).mp ha)) hg
  exact P.reversed.transport_direct hk hb (P.reversed_lip hl) (.inr ((P.right_iff M).mp ha))
    (g := g) (hg.imp (P.reversed_poly) id)

include hk hb hl in
private theorem transport_periodic_direct [NeZero N]
    (h : (P.model P.law).Rationality M ∨ (P.model P.law).PresentationHeight M)
    {g : ZMod N → H ⧸ P.lattice} (hg : Morphism P.layer P.lattice g) :
    Test d k M L (fun n => F (g (n : ZMod N))) := by
  obtain ⟨q,hq,he⟩ := P.lift_morphism hg
  obtain ⟨a,ha,hat⟩ := hq.lift_zmod
  refine ⟨P.model P.law,hk,h,a,ha,_,P.pull_bound P.law F hb,P.pull_lip P.law F hl,?_⟩
  intro n
  rw [(P.model P.law).project_eq.mpr (hat n),P.pull_project,he]

include hk hb hl in
theorem transport_periodic [NeZero N] (h : P.Height M)
    {g : ZMod N → H ⧸ P.lattice} (hg : Morphism P.layer P.lattice g) :
    Test d k M L (fun n => F (g (n : ZMod N))) := by
  rcases h with hr|ha|ha
  · exact P.transport_periodic_direct hk hb hl (.inl ((P.lie_iff M).mp hr)) hg
  · exact P.transport_periodic_direct hk hb hl (.inr ((P.left_iff M).mp ha)) hg
  exact P.reversed.transport_periodic_direct hk hb (P.reversed_lip hl)
    (.inr ((P.right_iff M).mp ha)) hg

#print axioms height_iff
#print axioms transport_segment
#print axioms transport_periodic
end Frame
end Cyclic.Orders.Nil.Malcev
end
