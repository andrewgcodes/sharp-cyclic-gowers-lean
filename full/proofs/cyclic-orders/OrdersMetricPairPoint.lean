import OrdersMetricPairWrite

/-! Restoring the column multiplies both the
difference and the residue coordinates. The two lifted
error bounds then add on the original scale. -/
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
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}
open ScaledPair (Pair)
open Response (Point)
open Response.Refine (Chosen)
open NearFour.PairProof (front back front_append back_append join_lifts)
variable {π : Vec r →+ G} {g : V →+ G} {Q H : ℝ} {M D : ℕ}

section
def Matches (π : Vec r →+ G) (g : V →+ G) (W : Vec d →ₗ[ℝ] V)
    (H : ℝ) (v : V × Vec d) (x : G) :=
  ∃ z : Vec d, ‖z‖ ≤ H ∧ (∀ i, ∃ k : ℤ, z i + v.2 i = k) ∧
    Close π H (x - g (v.1 + W v.2 + W z))

lemma multiply {W : Vec d →ₗ[ℝ] V} {x y : G} {a : V} {v : V × Vec d}
    (h : Matches π g W H v (D • (x-y))) (hy : Close π Q (M • y - g a))
    (hH : 0 ≤ Q) :
    Matches π g W (M*H+D*Q) (M • v + D • (a,(0:Vec d))) ((M*D) • x) := by
  obtain ⟨w,hw,hi,he⟩ := h
  obtain ⟨z,hz,hz',hs⟩ := combine hw hi he hy
  refine ⟨z,hz.trans (le_add_of_nonneg_right (by positivity)),?_,?_⟩
  · simpa only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero,Pi.neg_apply,sub_neg_eq_add] using hz'
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,map_nsmul,
    smul_add,map_add] at hs ⊢
  convert hs using 1
  abel

lemma Matches.mono {W : Vec d →ₗ[ℝ] V} {x : G} {v : V × Vec d}
    (h : Matches π g W H v x) (he : H ≤ Q) : Matches π g W Q v x := by
  obtain ⟨z,hz,hc,hr⟩ := h
  exact ⟨z,hz.trans he,hc,hr.mono he⟩

#print axioms multiply
end

/-! On two original points of agreement with matching
tags, the formula for the difference and a fitted column
give the required formula at the first point. -/
section
variable {X : Surface j e B (fun x => q • F x) U T}

theorem Matched.point
    (A : Matched π g X b d) (x : ZMod p) (hx : A.S x)
    (y z : ZMod p) (ho : (X.s x).own z = (X.s x).own y) (ht : B.tag z = B.tag y)
    {g₀ : ZMod p → ZMod p → G} (h₀ : F x z = g₀ x z) (h₁ : F x y = g₀ x y)
    (a : V) (L : Vec l →ₗ[ℝ] V) (Z : ZMod p → Vec l)
    (hy : Close π Q (M • g₀ x y - g (a+L (Z x)))) (hq : 0 ≤ Q) :
    let D := A.D*B.D*q
    Matches π g A.W (M*radius r d B.m e b+D*Q)
      ((writePair B A.c A.L y a L M D).eval (Fin.append (A.Z x) (Z x)) (B.Z z))
      ((M*D) • g₀ x z) := by
  have hm := A.ok x hx z y ho ht
  dsimp only [Pi.smul_apply] at hm
  rw [h₀,h₁,← smul_sub,← mul_smul] at hm
  dsimp only
  rw [write_eval]
  exact multiply hm hy hq

#print axioms Matched.point
end

end Cyclic.Orders.Joint.MetricWord
end
