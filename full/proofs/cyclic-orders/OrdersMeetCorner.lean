import OrdersMeetAnchors

/-! Take all three independent observation tests on
the same rectangle experiment. The input to the observation lemma
is already an integer array on the small cycle. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]



open Cyclic.Orders.NearFour.PairProof
open Rect (allCorners)
def CornersAt (A C : ℕ) :=
  ∀ {n p r j l e d : ℕ} [NeZero p], 2 ≤ n → j ≤ A*n →
    ∀ {F : ZMod p → ZMod p → ℝ} {T : ZMod p → Fin r → ℤ}, Digits.Tuple (A*n) T →
    ∀ h : NearFour.TripleTest j l e d F (lift T),
      ∃ B : AxisFamily (C*n) (lift T), Bounded _ B ∧ eps (C*n) ≤ pr (SplitEvent h B)

theorem corners (A : ℕ) (hA : 1 ≤ A) : ∃ C : ℕ, A ≤ C ∧ CornersAt A C := by
  obtain ⟨K,hK,hk⟩ := stages shared_aux (64*A) (by omega) univ
  obtain ⟨C,hC,hc⟩ := prepare K (by omega)
  refine ⟨C,by omega,?_⟩
  intro n p r j l e d _ hn hj F T hT h
  have ha : A*n ≤ 64*A*n := Nat.mul_le_mul_right n (by omega)
  have ht := hT.mono ha
  have hE : eps (64*A*n) ≤ pr (allCorners h.E) := by
    have hx := (pow_le_pow_left₀ (eps_pos j).le h.pop 64).trans (Rect.simultaneous h.E)
    rw [← eps_pow,Nat.mul_comm] at hx
    exact (eps_le (by rw [mul_assoc];omega)).trans hx
  have htag : Fintype.card (Tag j) ≤ 2^(64*A*n) :=
    (Fintype.card_fin _).le.trans (power_mono (hj.trans ha))
  have hother : Fintype.card (Joint j) ≤ 2^(64*A*n) := by
    simp only [Joint,Tag,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact power_mono (by rw [mul_assoc];omega)
  obtain ⟨S,E,hS,hsz,hsub,hp,hw⟩ := hk _ hn ht.1 T ht.2.2 ht.2.1 htag hother
    _ hE (cornerAxes _) (owner h.tag₁ h.tag₂ h.tag₃) (second h.tag₁ h.tag₂ h.tag₃)
  obtain ⟨B,hb,hB⟩ := hc hn (ht.mono (Nat.mul_le_mul_right _ hK)) hS hsz
  refine ⟨B,hb,(eps_le (Nat.mul_le_mul_right n hC)).trans (hp.trans (Cube.pr_mono ?_))⟩
  intro z hz
  exact ⟨hsub z hz,fun i => hB (part₁ h i z) (part₂ h i z)
    (hw i (mem_univ _) z hz)⟩

#print axioms corners
end Cyclic.Orders.Joint.Meet
end
