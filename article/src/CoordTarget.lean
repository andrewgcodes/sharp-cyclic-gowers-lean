import CoordDecoder
import CoordLift
import Mathlib.Algebra.BigOperators.Expect

/-! Intrinsic coordinate target, and its interpretation on the compact quotient. -/
noncomputable section
namespace Cyclic.Coord
open scoped BigOperators NNReal
set_option autoImplicit false
variable {N d D D' : ℕ} [NeZero N] {η η' : ℝ} {f : ZMod N → ℂ}

/-- Auxiliary law complexity for quantitative constructions. On boxes of
radius R ≥ 1 the degree-three operations grow cubically in R. -/
structure Model.Control (G : Model d) (M : ℝ) : Prop where
  one : 1 ≤ M
  mul : ∀ (R : ℝ), 1 ≤ R → ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖G.mul x y‖ ≤ M * R^3
  inv : ∀ (R : ℝ), 1 ≤ R → ∀ x, ‖x‖ ≤ R → ‖G.inv x‖ ≤ M * R^3
  mul_sub : ∀ (R : ℝ), 1 ≤ R → ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
    ‖G.mul x y - G.mul x' y'‖ ≤ M * R^2 * (‖x - x'‖ + ‖y - y'‖)
  inv_sub : ∀ (R : ℝ), 1 ≤ R → ∀ x x', ‖x‖ ≤ R → ‖x'‖ ≤ R →
    ‖G.inv x - G.inv x'‖ ≤ M * R^2 * ‖x - x'‖

/-- The inverse-theorem conclusion. Both conventions for height are bounded. -/
def Target (D : ℕ) (η : ℝ) (f : ZMod N → ℂ) : Prop :=
  ∃ d ≤ D, ∃ G : Model d, G.Rationality 2 ∧ G.PresentationHeight 2 ∧
    ∃ g : Vec d, G.Linear N g ∧ ∃ F : Vec d → ℂ, ∃ A L : ℝ,
      0 ≤ A ∧ 0 ≤ L ∧ A + L ≤ 1 ∧ G.Decoder A L F ∧
      η ≤ ‖𝔼 n, f n * F (G.orbit g n)‖

lemma Target.mono (h : Target D η f) (hD : D ≤ D') (hη : η' ≤ η) : Target D' η' f := by
  obtain ⟨d,hd,G,hr,hp,g,hg,F,A,L,ha,hl,hs,hf,hc⟩ := h
  exact ⟨d,hd.trans hD,G,hr,hp,g,hg,F,A,L,ha,hl,hs,hf,hη.trans hc⟩

lemma Model.ofVec_pow (G : Model d) (x : Vec d) (n : ℕ) :
    G.ofVec (G.pow x n) = G.ofVec x ^ n := by
  induction n with
  | zero => rw [pow_zero, _root_.pow_zero]; rfl
  | succ n ih =>
    rw [Model.pow_succ, _root_.pow_succ, ← ih]
    rfl

omit [NeZero N] in
lemma Model.linear_iff (G : Model d) (g : Vec d) :
    G.Linear N g ↔ G.ofVec g ^ N ∈ G.lattice := by
  rw [← G.ofVec_pow]
  rfl

theorem Target.quotient (h : Target D η f) :
    ∃ d ≤ D, ∃ G : Model d, G.Rationality 2 ∧ G.PresentationHeight 2 ∧
      ∃ g : G.Point, g ^ N ∈ G.lattice ∧
      ∃ F : G.Space → ℂ, ∃ A L : ℝ≥0, A+L ≤ 1 ∧
        (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧
        η ≤ ‖𝔼 n, f n * F (QuotientGroup.mk (g ^ n.val))‖ := by
  obtain ⟨d,hd,G,hr,hp,g,hg,F,A,L,ha,hl,hs,hf,hc⟩ := h
  obtain ⟨u,hu,hub,hul⟩ := hf.quotient hl
  refine ⟨d,hd,G,hr,hp,_,(G.linear_iff g).mp hg,u,⟨A,ha⟩,⟨L,hl⟩,hs,hub,hul,?_⟩
  have he (n : ZMod N) : u (QuotientGroup.mk (G.ofVec g ^ n.val)) = F (G.orbit g n) := by
    rw [← G.ofVec_pow]
    exact hu _
  simpa only [he] using hc

#print axioms Target.quotient
end Cyclic.Coord
