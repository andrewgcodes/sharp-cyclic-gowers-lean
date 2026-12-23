import OrdersMetricFifthPairs
import OrdersScalePeel

/-! Evaluate the readout in the real cover only at
integer fine coordinates. The radius after the sum does not
depend on the magnitudes of the individual axis lengths. -/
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
open NearFour.ShortGrid (Coeff)
open Scale (bundle evaluate)
open Response.TripleSlope (entry)
variable {X : ZMod p → Vec d} {h : ℕ} {sl : ScaledPair.Pair p → Coeff d →+ G}

section
omit [Module ℝ V] in
lemma commute (w : Coeff d) (z : Fin d → V) :
    evaluate w (productMap d g z) = g (evaluate w z) := by
  simp [evaluate,productMap,map_sum,map_zsmul]


def Witness.congruent (U : Witness π g E i f n l) (z : ScaledPair.Pair p) (w : Vec l) :=
  ‖w‖ ≤ (2:ℝ)^n ∧
    (∀ j, ∃ a : ℤ, w j - (residue U.P j).eval (U.X z.1) (U.Y z.2) = a) ∧
    Close π (2^n) (U.D • f z.1 z.2 -
      g ((main U.P U.W).eval (U.X z.1) (U.Y z.2) + U.W w))

def Witness.gate (U : Witness π g E i f n l) (z : ScaledPair.Pair p) : Vec l :=
  if h : ∃ w, U.congruent z w then h.choose else 0

lemma Witness.gate_spec (U : Witness π g E i f n l) {x : Point (ZMod p)} (hx : E x) :
    U.congruent (companion i x) (U.gate (companion i x)) := by
  have he : ∃ w, U.congruent (companion i x) w := U.expand hx
  rw [Witness.gate,dif_pos he]
  exact he.choose_spec

#print axioms Witness.gate_spec

theorem contract [NeZero p] (P : Joint.Chart.Data h K C X)
    (hK : 2 ≤ K) (hC : K^7 ≤ C)
    (W : Witness (Scale.flatten (bundle π P.weight) 1)
      (productMap d g) E i (Response.Refine.column P sl) n l)
    (t : Point (ZMod p)) (ht : E t) :
    let z := companion i t
    let x := W.X z.1
    let y := W.Y z.2
    ∃ w : Vec l, w = W.gate z ∧ ‖w‖ ≤ 2^n ∧
      (∀ j, ∃ a : ℤ, w j - (residue W.P j).eval x y = a) ∧
      Close π (d*((((K^2)^10:ℕ):ℝ)*2^n))
        (W.D • sl z (P.fine (entry i t)) -
          g (evaluate (P.fine (entry i t)) ((main W.P W.W).eval x y + W.W w))) := by
  obtain ⟨hw,hi,he⟩ := W.gate_spec ht
  rw [Scale.error_iff _ zero_lt_one (by positivity),one_mul] at he
  have hx := Scale.apply_close (P.weight_pos hK hC) (by positivity)
    (B:=(K^2)^10) (x:=P.fine (entry i t)) (P.parts.small _) he
  rw [Fintype.card_fin,map_sub,map_nsmul,Response.Refine.column,P.pack_apply,commute] at hx
  exact ⟨_,rfl,hw,hi,hx⟩

#print axioms contract
end

/-! A single product clears all three companion
multipliers, and each error is scaled only once. -/
section
omit [Module ℝ V] in
lemma clears {D M : ℕ} {R : ℝ} {x : G} {v : V}
    (hm : D ∣ M) (he : Close π R (D • x - g v)) :
    Close π (M*R) (M • x - g ((M/D) • v)) := by
  have hr : 0 ≤ R := by obtain ⟨z,hz,_⟩ := he;exact (norm_nonneg _).trans hz
  have h := he.nsmul (M/D)
  rw [smul_sub,← mul_smul,Nat.div_mul_cancel hm,← map_nsmul] at h
  exact h.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self _ _)) hr)

lemma multiplier (D : Fin 3 → ℕ) (hD : ∀ i, 1 ≤ D i) (hu : ∀ i, D i ≤ 2^n) :
    ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2^(3*n) ∧ ∀ i, D i ∣ M := by
  refine ⟨∏ i, D i,by change 0 < ∏ i, D i;exact prod_pos (fun i _ => hD i),?_,fun i => dvd_prod_of_mem D (mem_univ i)⟩
  apply (prod_le_prod' (s:=univ) (fun i _ => hu i)).trans_eq
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm n 3]

#print axioms clears
#print axioms multiplier
end

end Cyclic.Orders.Joint.MetricWord
end
