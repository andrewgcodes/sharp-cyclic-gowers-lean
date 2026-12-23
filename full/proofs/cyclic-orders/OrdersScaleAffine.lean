import OrdersScaleLift

/-! Use the mixed lifting theorem with the identity on the
target group. The metric radius is normalized before applying
that theorem, independently of the short-period projection. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]

def NearQuad {H : Type} [AddCommGroup H]
    (F : (Fin r → Vec d) →+ G) (R : ℝ) (S : H → Prop) (f : H → G) (q : H × H × H) :=
  Quad S q ∧ Close F R (alt4 f q)

theorem affine (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    R ≤ p → ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
      {r d : ℕ}, r*d ≤ 2^(A*n) →
    ∀ (F : (Fin r → Vec d) →+ G) (cover : V →+ G), Function.Surjective cover →
    ∀ (S : ZMod p → Prop) (f : ZMod p → G) (B : ℝ), 0 < B →
      eps (A*n) ≤ pr (NearQuad F B S f) →
      ∃ (T : ZMod p → Prop) (q l : ℕ) (Z : ZMod p → Vec l) (c : V) (L : Vec l →ₗ[ℝ] V),
        (∀ x, T x → S x) ∧ eps (C*n) ≤ pr T ∧
        1 ≤ q ∧ q ≤ 2^(C*n) ∧ Lifts (C*n) Z ∧
        ∀ x, T x → Close F (B*2^(C*n)) (q • f x - cover (c+L (Z x))) := by
  obtain ⟨C,hC,h⟩ := NearFour.Metric.mixed A ha
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp G V _ _ _ r d hd F cover hs S f B hb he
  have hg : eps (A*n) ≤ pr (NearFour.Metric.Good (flatten F B) S f) := by
    refine he.trans (Cube.pr_mono (fun q hq => ⟨hq.1,?_⟩))
    rw [error_iff F hb zero_le_one,mul_one]
    exact hq.2
  obtain ⟨T,q,l,Z,c,L,hT,hp',hq,hq',hz,hf⟩ := hR hp hd _ (AddMonoidHom.id _) cover hs S f hg
  exact ⟨T,q,l,Z,c,L,hT,hp',hq,hq',hz,fun x hx =>
    (error_iff F hb (by positivity) _).mp (hf x hx)⟩

#print axioms affine
end Cyclic.Orders.Joint.Scale
end
