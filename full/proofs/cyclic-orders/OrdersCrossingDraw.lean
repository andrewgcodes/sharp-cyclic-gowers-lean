import OrdersCrossingSeeds

/-! Use common translation parameters for the shifted row
and for the public columns, then draw one filter and one
sample progression. The resulting row has no frequency input. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}


abbrev Draw (p : ℕ) := ZMod p × ZMod p × ZMod p × Trial p

def regressed (A : I → ZMod p → ZMod p → ℂ) (c : ZMod p → I → ℂ)
    (T N B : ℕ) (d : Draw p) (t : ZMod p) :=
  trialRow (columns A t d.2.2.1) (shifted (blend A c) t d.1 d.2.1) T N B d.2.2.2

lemma draw_average (F : Draw p → ℝ) :
    (𝔼 d, F d) = 𝔼 s, 𝔼 v, 𝔼 u, 𝔼 a, F (s,v,u,a) := by
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun s _ => ?_
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun v _ => ?_
  rw [← univ_product_univ,expect_product]

lemma regressed_bdd [Nonempty I] [NeZero T] [NeZero N]
    (ha : ∀ i x, Bdd (A i x)) (hc : ∀ y, budget (c y)) (d : Draw p) (t : ZMod p) :
    Bdd (regressed A c T N B d t) :=
  trial_row_bdd (columns_bdd ha t d.2.2.1)
    (shifted_bdd _ (blend_bdd ha hc) t d.1 d.2.1) d.2.2.2

theorem frequency_gain [Nonempty I] [NeZero T] [NeZero N]
    (h : Tuning p (Fintype.card (I × I)) T N B α δ ε)
    (ha : ∀ i x, Bdd (A i x)) (hc : ∀ y, budget (c y)) (t j : ZMod p) :
    hitFraction (blend A c) α (t,j) * seedGain T δ ≤
      𝔼 d, ‖hat (regressed A c T N B d t) j‖^2 := by
  rw [draw_average,hitFraction,expect_mul]
  refine expect_le_expect fun s _ => ?_
  rw [expect_mul]
  refine expect_le_expect fun v _ => ?_
  rw [expect_mul]
  refine expect_le_expect fun u _ => ?_
  split
  next hh =>
    rw [one_mul]
    obtain ⟨hj,k,hk⟩ := public_hit A hc hh
    exact trial_gain h (columns_bdd ha t u)
      (shifted_bdd _ (blend_bdd ha hc) t s v) hk hj
  rw [zero_mul]
  exact expect_nonneg fun _ _ => sq_nonneg _

#print axioms draw_average
#print axioms regressed_bdd
#print axioms frequency_gain

end Cyclic.Orders.Joint.Crossing
end
