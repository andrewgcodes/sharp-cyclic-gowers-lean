import OrdersMetricPairScaled

/-! Apply the two real linear projections only to the
chosen formula. The residue polynomial, with its minus sign,
uses exactly the same visible arguments as the main one. -/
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

section
variable {d₀ : ℕ}

def main (P : BiForm (V × Vec d) n m) (W : Vec d →ₗ[ℝ] V) : BiForm V n m :=
  P.observe (LinearMap.fst ℝ V (Vec d) + W.comp (LinearMap.snd ℝ V (Vec d)))

def residue (P : BiForm (V × Vec d) n m) (i : Fin d) : NearFour.BiAffine n m :=
  P.scalar (-((LinearMap.proj i).comp (LinearMap.snd ℝ V (Vec d))))

lemma main_eval (P : BiForm (V × Vec d) n m) (W : Vec d →ₗ[ℝ] V) (x y) :
    (main P W).eval x y = (P.eval x y).1 + W (P.eval x y).2 :=
  P.observe_eval _ _ _

lemma residue_eval (P : BiForm (V × Vec d) n m) (i : Fin d) (x y) :
    (residue P i).eval x y = -((P.eval x y).2 i) :=
  P.scalar_eval _ _ _

#print axioms main_eval
#print axioms residue_eval
end

/-! Expose the full simultaneous congruence in scalar
coordinates together with the original metric estimate. -/
section
theorem Witness.expand (U : Witness π g E i f n d) {t : Point (ZMod p)} (ht : E t) :
    let z := companion i t
    let x := U.X z.1
    let y := U.Y z.2
    ∃ w : Vec d, ‖w‖ ≤ 2^n ∧
      (∀ j, ∃ a : ℤ, w j - (residue U.P j).eval x y = a) ∧
      Close π (2^n) (U.D • f z.1 z.2 - g ((main U.P U.W).eval x y + U.W w)) := by
  obtain ⟨w,hw,hi,he⟩ := U.ok t ht
  refine ⟨w,hw,fun j => ?_,?_⟩
  · rw [residue_eval,sub_neg_eq_add]
    exact hi j
  rw [main_eval]
  exact he

#print axioms Witness.expand
end

end Cyclic.Orders.Joint.MetricWord
end
