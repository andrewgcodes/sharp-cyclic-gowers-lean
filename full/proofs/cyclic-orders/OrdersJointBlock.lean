import OrdersNearFourBlockAPI
import OrdersApexClock
import OrdersDenomTruncate

/-! Quantitative prime tests that already carry a suspension on
each complete cyclic block, with the dimension budget independent
of the number of bits of regularity. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Finset
open NearFour (blockIndex)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false

def Block {p : ℕ} [NeZero p] (k D n : ℕ) (g : ZMod p → ℂ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (t : ZMod N) (q : Fin (copies N p)),
    ∃ d ≤ D, ∃ G : Nil.Model d, G.step = k ∧ G.Realized ∧
      ∃ a, G.Linear N a ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (G.pow a i)) ∧
      ∀ x y : ZMod N,
        |cutoff (x-t) - cutoff (y-t)| ≤ (2:ℝ)^n * G.dist (G.orbit a x) (G.orbit a y) ∧
        |cutoff (x-t)| * ‖g (blockIndex p t q.val x) - g (blockIndex p t q.val y)‖ ≤
          (2:ℝ)^n * G.dist (G.orbit a x) (G.orbit a y)

variable {p D E n m k : ℕ} [NeZero p] {g : ZMod p → ℂ}

theorem Block.mono (h : Block k D n g) (hd : D ≤ E) (hb : n ≤ m) : Block k E m g := by
  intro N _ u q
  obtain ⟨d,hle,G,hs,hr,a,ha,hi,hl⟩ := h u q
  refine ⟨d,hle.trans hd,G,hs,hr,a,ha,hi,fun x y => ?_⟩
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb) (G.dist_nonneg (G.orbit a x) (G.orbit a y))
  exact ⟨(hl x y).1.trans ht,(hl x y).2.trans ht⟩

theorem Block.conj (h : Block k D n g) : Block k D n (fun x => conj (g x)) := by
  intro N _ u q
  obtain ⟨d,hle,G,hs,hr,a,ha,hi,hl⟩ := h u q
  refine ⟨d,hle,G,hs,hr,a,ha,hi,fun x y => ⟨(hl x y).1,?_⟩⟩
  rw [← map_sub,Complex.norm_conj]
  exact (hl x y).2


theorem Block.relax {l : ℕ} (h : Block k D n g) (hl : k ≤ l) : Block l D n g := by
  intro N _ t q
  obtain ⟨d,hd,G,hk,hG,a,ha,hi,hL⟩ := h t q
  let hw := fun i => (G.degree i).trans (hk.le.trans hl)
  let J := G.withStep l hw
  have heq (x y) : J.comm x y = G.comm x y := by
    have hinv (z) : J.inv z = G.inv z := J.inv_unique (G.mul_inv z)
    rw [Nil.Model.comm,hinv]
    rfl
  have hrat : J.Rationality 1 := by
    have hr : G.Rationality 1 := (G.rationality_iff _).mpr hG.lie_height
    intro i j u
    unfold Nil.Model.bracket
    simp_rw [heq]
    exact hr i j u
  have hht : J.PresentationHeight 1 := by
    have hp : G.PresentationHeight 1 :=
      (G.presentation_iff _).mpr (by simpa using hG.group_height)
    intro i j u
    rw [heq]
    exact hp i j u
  let π := G.fromStep l hw
  have hpow (i) : J.pow a i = G.pow a i := π.pow a i
  refine ⟨d,hd,J,rfl,J.realized hrat hht,a,?_,?_,?_⟩
  · rw [Nil.Model.Linear,hpow]
    exact ha
  · intro i hi' hiN
    rw [hpow]
    exact hi i hi' hiN
  intro x y
  have he : G.dist (G.orbit a x) (G.orbit a y) ≤ J.dist (J.orbit a x) (J.orbit a y) := by
    have H := (π.nonexpanding (fun _ => le_rfl)).dist_le_mul
      (J.project (J.orbit a x)) (J.project (J.orbit a y))
    rw [NNReal.coe_one,one_mul] at H
    unfold Nil.Model.orbit
    rw [← hpow,← hpow]
    exact H
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^n)
  exact ⟨(hL x y).1.trans hh,(hL x y).2.trans hh⟩

#print axioms Block.relax
end Cyclic.Orders.Joint
end
