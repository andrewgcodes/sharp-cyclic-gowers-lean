import OrdersMetricPairComplete

/-! Retain the two original line estimates while
restricting triples. Ambient metric and lift costs are
unchanged. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open ScaledPair (Extension Source)
open Response (Point)
open Response.Refine (Chosen)
variable {J K B D v u : ℕ}
open Response.TripleSlope (companion)
open NearFour.Metric (Close)
open NearFour.Slope (Quad alt4)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {π : Vec r →+ G} {g : V →+ G}
    {i : Fin 3} {f : ZMod p → ZMod p → G} {E E' : Point (ZMod p) → Prop}


lemma narrow [NeZero p] (h : Chosen π m E i f) (hs : ∀ t, E' t → E t) :
    Chosen π m E' i f := by
  have sub (a x) : Response.Refine.shadow E' i a x → Response.Refine.shadow E i a x := by
    rintro ⟨z,hz⟩
    exact ⟨z,hs _ hz⟩
  constructor
  · rintro z ⟨a,b,c⟩ ⟨ha,hb,hc,hd⟩
    exact h.1 z _ ⟨sub _ _ ha,sub _ _ hb,sub _ _ hc,sub _ _ hd⟩
  rintro z ⟨a,b,c⟩ ⟨ha,hb,hc,hd⟩
  exact h.2 z _ ⟨sub _ _ ha,sub _ _ hb,sub _ _ hc,sub _ _ hd⟩

structure Witness (π : Vec r →+ G) (g : V →+ G)
    (S : Point (ZMod p) → Prop) (i : Fin 3) (f : ZMod p → ZMod p → G) (n d : ℕ) where
  a : ℕ
  b : ℕ
  X : ZMod p → Vec a
  Y : ZMod p → Vec b
  hx : NearFour.Lifts n X
  hy : NearFour.Lifts n Y
  D : ℕ
  lo : 1 ≤ D
  hi : D ≤ 2^n
  P : BiForm (V × Vec d) a b
  W : Vec d →ₗ[ℝ] V
  ok : ∀ t, S t →
    let z := companion i t
    Matches π g W (2^n) (P.eval (X z.1) (Y z.2)) (D • f z.1 z.2)

def OnTriples.witness [NeZero p] (h : OnTriples π g E i f n d) :
    Witness π g h.S i f n d :=
  ⟨h.a,h.b,h.X,h.Y,h.hx,h.hy,h.D,h.lo,h.hi,h.P,h.W,h.ok⟩

theorem Witness.restrict (h : Witness π g E i f n d)
    (hs : ∀ z, E' z → E z) (hn : n ≤ m) :
    Nonempty (Witness π g E' i f m d) := by
  refine ⟨⟨h.a,h.b,h.X,h.Y,h.hx.mono hn,h.hy.mono hn,h.D,h.lo,
    h.hi.trans (Nat.pow_le_pow_right (by decide) hn),h.P,h.W,?_⟩⟩
  exact fun z hz => (h.ok z (hs z hz)).mono (pow_le_pow_right₀ (by norm_num) hn)

#print axioms narrow
#print axioms Witness.restrict

end Cyclic.Orders.Joint.MetricWord
end
