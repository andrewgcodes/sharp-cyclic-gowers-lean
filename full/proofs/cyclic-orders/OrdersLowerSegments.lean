import OrdersLowerTests
import OrdersLowerLift
import OrdersLowerScale

/-! Full intervals without endpoint conditions. The clock is an aid to
equidistribution. The relevant dimension is that of the original group
even for arbitrary fixed competitor step. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance Finset
open scoped Classical NNReal BigOperators ComplexConjugate
set_option autoImplicit false
variable {d m r D : ℕ} {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}

def SegmentTest (G : Model d) (L : ℝ≥0) (ε : ℝ) (f : Family) (p : ℕ) : Prop :=
  ∀ [NeZero p], ∀ g : ℤ → Vec d, G.Curve g → ∀ F : G.Space → ℂ,
    (∀ x, ‖F x‖ ≤ 1) → (LipschitzWith L F ∨ G.WordLipschitz L F) →
      ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ ≤ ε

def SegmentCancel (D : ℕ) (f : Family) : Prop :=
  ∀ d, d < D → ∀ G : Model d, ∀ (L : ℝ≥0) (ε : ℝ), 0 < ε → ∃ P : ℕ,
    ∀ p, Nat.Prime p → P ≤ p → SegmentTest G L ε f p

theorem clock_cancels (h : ClockSmall u) :
    SegmentCancel (dim m r) (fun p _ => signal m r (u p)) := by
  intro d hd J L ε he
  let R := 8/ε
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨K,hK⟩ := clock_lift J (show 0 ≤ (L:ℝ)*d by positivity) hR
  obtain ⟨P,hP⟩ := uniform_clock h (half_pos he) J hd K
  refine ⟨max P ⌈R⌉₊,?_⟩
  intro p hp ht _ g hg F hf hl
  have hsize : R ≤ p := (Nat.le_ceil R).trans (Nat.cast_le.mpr (le_of_max_le_right ht))
  have hdec := word_decoder (G := J) hf (hl.elim J.word_lipschitz id)
  obtain ⟨v,hv,B,hb,hu,hL,hh⟩ := hK p hsize hg hdec
  have htest := hP p hp (le_of_max_le_left ht) v hv B hb hu hL
  refine (Sharp.Obstruction.segment_error (a := fun x : ZMod p => F (J.project (g x.val)))
    (b := fun x => B ((Period.H J).project (v.rep x))) (fun x => (signal_norm (u p) x).le)).trans ?_
  apply (add_le_add htest hh).trans
  unfold R
  rw [div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem segment_family (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], (1/4:ℝ)^(m*r) ≤ Gowers.U (m+2) (f p)) ∧
      SegmentCancel (dim m r) f := by
  obtain ⟨u,hu⟩ := joint_free_cycles (model m r)
  have hs : ClockSmall u := by
    intro F hF e J he B hB ε hε
    exact clock_mixed_small hm hr hu hF J he B hB hε
  let f : Family := fun p _ => if Odd p then signal m r (u p) else fun _ => 1
  refine ⟨f,?_,?_,?_⟩
  · intro p _ x
    unfold f
    split
    · exact signal_norm _ _
    · exact norm_one
  · intro p _
    unfold f
    split
    · next hodd => exact signal_lower hodd _
    · rw [Gowers.U_const,norm_one]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro d hd J L ε he
    obtain ⟨P,hP⟩ := clock_cancels hs d hd J L ε he
    refine ⟨max P 3,?_⟩
    intro p hp ht _ g
    have hodd := hp.odd_of_ne_two (by omega)
    simpa only [f,if_pos hodd] using hP p hp (le_of_max_le_left ht) g

theorem SegmentCancel.uniform {f : Family} (h : SegmentCancel D f) (k M : ℕ)
    (L : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, ∀ p, Nat.Prime p → P ≤ p → ∀ d, d < D → ∀ G : Model d,
      G.step ≤ k → G.PresentationHeight M → SegmentTest G L ε f p := by
  choose P hP using fun i : Fin (k+1) =>
    uniform_models (D := D) (k := i.val) (M := M)
      (fun _ G => SegmentTest G L ε f) (fun d hd G => h d hd G L ε he)
  refine ⟨univ.sup P,?_⟩
  intro p hp ht d hd G hs hG _ g
  let i : Fin (k+1) := ⟨G.step,Nat.lt_succ_of_le hs⟩
  exact hP i p hp ((le_sup (f := P) (mem_univ i)).trans ht) d hd G rfl hG g

theorem segment_threshold (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ (D : ℕ) (f : Family), scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (D:ℝ) ∧
      (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧ SegmentCancel D f := by
  obtain ⟨m,r,hm,hm',hr,hlo,hhi⟩ := choose_blocks (m := s-2) (by omega) hδ hu
  obtain ⟨f,hf,hn,hc⟩ := segment_family m r hm hr
  exact ⟨dim m r,f,hhi,hf,fun p _ => hlo.trans ((hn p).trans (Gowers.U_mono (by omega) _)),hc⟩

theorem segment_lower (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, ∀ G : Model d, G.step ≤ k → G.PresentationHeight M →
          ∀ g : ℤ → Vec d, G.Curve g →
          ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → (LipschitzWith L F ∨ G.WordLipschitz L F) →
          η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ →
            scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ) := by
  obtain ⟨D,f,hd,hf,hn,hc⟩ := segment_threshold s hs hδ hu
  refine ⟨f,hf,hn,?_⟩
  intro k M L η he
  obtain ⟨P,hP⟩ := hc.uniform k M L (half_pos he)
  refine ⟨P,?_⟩
  intro p _ hp ht d G hs' hG g hg F hF hl hm
  apply hd.trans
  apply Nat.cast_le.mpr
  by_contra! hd'
  exact (not_lt_of_ge (hm.trans (hP p hp ht d hd' G hs' hG g hg F hF hl))) (half_lt_self he)

#print axioms clock_cancels
#print axioms segment_family
#print axioms segment_threshold
#print axioms segment_lower
end Cyclic.Orders.Nil.Lower
end
