import SharpControlSuspension

/-! The finite analytic transfer with a separate seminorm budget. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Gowers
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {N n C P D : ℕ} {δ η L : ℝ} [NeZero N] {f g : ZMod N → ℂ}

/-- A fixed-scale prime assertion. L and the prime threshold may be
arbitrarily large, but are fixed before choosing a group order. -/
def PrimeAt (D : ℕ) (L : ℝ) (P : ℕ) (δ η : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
    ∃ g, Lifted D L g ∧ η ≤ ‖𝔼 x, f x * conj (g x)‖

theorem finite_transfer {δ₀ : ℝ} (h : PrimeAt D L P δ₀ η) (hL : 0 ≤ L)
    (hδ : δ₀ ≤ δ/1024) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ Gowers.U 4 f) :
    ∃ g, Periodic (1+3*D) (cost D L) g ∧ min (δ/16) η ≤ corr f g := by
  let T := fun (p : ℕ) (g : ZMod p → ℂ) =>
    ∃ b, Lifted D L b ∧ g = (fun x => conj (b x))
  have hp : PrimeBound T P (δ/1024) η := by
    intro p _ hprime hP f' hf' hu'
    obtain ⟨b,hb,hc⟩ := h p hprime hP f' hf' (hδ.trans hu')
    exact ⟨_,⟨b,hb,rfl⟩,fun x => by simpa only [Complex.norm_conj] using hb.bound x,hc⟩
  have hpull (p : ℕ) (hprime : Nat.Prime p) (_ : P ≤ p) (_ : 8*N ≤ p)
      (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ) (hg : T p g)
      (_ : ∀ x, ‖g x‖ ≤ 1) : Periodic (1+3*D) (cost D L) (pullTest t m.val g) := by
    let _ : NeZero p := ⟨hprime.ne_zero⟩
    obtain ⟨b,hb,rfl⟩ := hg
    exact hb.pull hL t m
  obtain ⟨b,hb,_,hc⟩ := Gowers.transfer hp (Periodic (1+3*D) (cost D L))
    (fun _ => character D L) hpull hf hu
  exact ⟨b,hb,hc⟩

lemma eps_mono {a b : ℕ} (h : a ≤ b) : eps b ≤ eps a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma dyadic (hp : PrimeAt (C*n^2) L P (eps n) (eps (C*n))) (hL : 0 ≤ L)
    (hd : eps n ≤ δ/1024) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ Gowers.U 4 f) :
    ∃ g, Periodic (1+3*(C*n^2)) (cost (C*n^2) L) g ∧ eps (n*(C+1)) ≤ corr f g := by
  obtain ⟨g,hg,hc⟩ := finite_transfer hp hL hd hf hu
  have h1 : n ≤ n*(C+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have h2 : C*n ≤ n*(C+1) := by rw [Nat.mul_comm C,Nat.mul_add]; omega
  have h0 : 0 < eps n := by unfold eps; positivity
  exact ⟨g,hg,(le_min ((eps_mono h1).trans (by linarith)) (eps_mono h2)).trans hc⟩

/-- Descend to the compact Lie quotient, preserving the same function
and the same seminorm bound in either metric. -/
lemma Periodic.realize (hg : Periodic D L g) (hL : 0 ≤ L) (hc : η ≤ corr f g) :
    ∃ d ≤ D, ∃ G : Coord.Model d, G.Realized ∧ ∃ u : G.Point, u^N ∈ G.lattice ∧
      ∃ F : G.Space → ℂ, ∃ A : ℝ≥0, (A:ℝ) ≤ L ∧ (∀ x, ‖F x‖ ≤ 1) ∧
        LipschitzWith A F ∧ G.WordLipschitz A F ∧
        η ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (u ^ x.val)))‖ := by
  obtain ⟨d,hd,G,hr,u,hu,F,hF,he⟩ := hg
  obtain ⟨F',hf,hb,hl⟩ := hF.quotient hL
  refine ⟨d,hd,G,hr,G.ofVec u,(G.linear_iff u).mp hu,F',⟨L,hL⟩,le_rfl,
    hb,hl,G.word_lipschitz hl,?_⟩
  have hev (x : ZMod N) : conj (F' (QuotientGroup.mk (G.ofVec u ^ x.val))) = g x := by
    rw [← G.ofVec_pow]
    exact (congrArg conj (hf _)).trans (he x)
  simpa only [hev,corr] using hc

#print axioms finite_transfer
#print axioms dyadic
#print axioms Periodic.realize
end Cyclic.Sharp.Transfer
