import OrdersControlTransferBlock
import OrdersPartnersTransferAll

/-! Apply the prime-to-cyclic transfer with the same finite family for
all moduli. At the output both the generator and the readout live on
the unit-height ambient group, and the correlation has not been scaled. -/
noncomputable section
namespace Cyclic.Orders.Nil.Transfer
open Gowers
open Sharp (eps)
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {s D N : ℕ} {L η : ℝ}

def From (S : Finset Source) (p : ℕ) (g : ZMod p → ℂ) :=
  ∃ T ∈ S, ∃ u : ZMod p → Vec T.d, T.G.Polynomial u ∧
    g = (fun x => conj (T.F (u x)))

lemma dyadic (hs : 2 ≤ s) (he : UnitEmbed) (h : FinitePrime s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ B : ℝ, 1 ≤ B ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), eps n ≤ δ/2048 →
        ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ U s f →
          ∃ g, Periodic s (dimension s (C*n^C)) B g ∧ eps (C*n) ≤ corr f g := by
  obtain ⟨C,hC,hprime⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨S,P,hS,hP⟩ := hprime n hn
  obtain ⟨B,hB,hpull⟩ := uniform_pull hs he hS
  refine ⟨B,(by norm_num : (1:ℝ) ≤ 8).trans hB,?_⟩
  intro N _ δ hd f hf hu
  have hp : Nil.PrimeBound s (From S) P (δ/2048) (eps (C*n)) := by
    intro p _ hp hge f' hf' hu'
    obtain ⟨T,hT,u,hu,hcorr⟩ := hP p hp hge f' hf' (hd.trans hu')
    obtain ⟨L,_,hl⟩ := (hS _ hT).2.2
    exact ⟨_,⟨T,hT,u,hu,rfl⟩,fun x => by rw [Complex.norm_conj];exact hl.1 _,hcorr⟩
  have hblock (p : ℕ) (hpp : Nat.Prime p) (_ : P ≤ p) (_ : 8*N ≤ p)
      (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ) (hg : From S p g)
      (_ : ∀ x, ‖g x‖ ≤ 1) : Periodic s (dimension s (C*n^C)) B (pullTest t m.val g) := by
    let _ : NeZero p := ⟨hpp.ne_zero⟩
    obtain ⟨T,hT,u,hpoly,rfl⟩ := hg
    exact hpull T hT hpoly t m
  obtain ⟨g,hg,_,hcg⟩ := Nil.transfer hs hp (Periodic s (dimension s (C*n^C)) B)
    (fun _ => character hs (dimension_pos _ _) hB) hblock hf hu
  have hl : eps (C*n) ≤ eps n := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left n hC))
  have hz : 0 < eps n := by unfold eps;positivity
  exact ⟨g,hg,(le_min (hl.trans (by linarith)) le_rfl).trans hcg⟩

lemma Periodic.realize [NeZero N] {f g : ZMod N → ℂ} (h : Periodic s D L g)
    (hL : 0 ≤ L) (hc : η ≤ corr f g) :
    ∃ d ≤ D, ∃ G : Model d, G.step = s-1 ∧ G.Realized ∧
      ∃ a : G.Point, a^N ∈ G.lattice ∧ ∃ F : G.Space → ℂ, ∃ K : ℝ≥0, (K:ℝ) ≤ L ∧
        (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith K F ∧ G.WordLipschitz K F ∧
          η ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨d,hd,G,hg,hr,hp,u,hu,A,hA,ha⟩ := h
  obtain ⟨F,hF,hb,hl⟩ := hA.quotient hL
  refine ⟨d,hd,G,hg,G.realized hr hp,G.ofVec u,(G.linear_iff _).mp hu,
    F,⟨L,hL⟩,le_rfl,hb,hl,G.word_lipschitz hl,hc.trans_eq ?_⟩
  unfold corr
  congr 1
  apply Finset.expect_congr rfl
  intro x _
  rw [← G.ofVec_pow]
  change f x * g x = f x * conj (F (G.project (G.orbit u x)))
  rw [hF,ha]

#print axioms dyadic
#print axioms Periodic.realize
end Cyclic.Orders.Nil.Transfer
