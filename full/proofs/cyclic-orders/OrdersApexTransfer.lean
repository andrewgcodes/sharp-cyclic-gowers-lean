import OrdersApexPrimeDefs
import OrdersApexRates
import OrdersControlTransferFinite

/-! Blockwise suspension costs at most a fixed factor per block.
The test menu, and hence the common Lipschitz bound, is fixed before
the order of the cyclic group is specified. -/
noncomputable section
namespace Cyclic.Orders.Nil.Transfer
open Gowers
open Sharp (eps)
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {s D : ℕ}

def PullBlocks (s : ℕ) : Prop :=
  ∀ {T : Source} {D : ℕ}, T.G.step = s-1 → Units.Blocks T.G D →
    (∃ L : ℝ, 0 ≤ L ∧ T.G.Decoder 1 L T.F) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ZMod p → Vec T.d},
      T.G.Polynomial u → ∀ (t : ZMod N) (m : Fin (copies N p)),
        Periodic s (dimension s (s^2) * D) B (pullTest t m.val (fun y => conj (T.F (u y))))

lemma uniform_blocks {S : Finset Source} (pull : PullBlocks s)
    (hg : ∀ T ∈ S, Units.Blocks T.G D ∧ T.G.step = s-1 ∧
      ∃ L : ℝ, 0 ≤ L ∧ T.G.Decoder 1 L T.F) :
    ∃ B : ℝ, 8 ≤ B ∧ ∀ T ∈ S, ∀ {N p : ℕ} [NeZero N] [NeZero p]
      {u : ZMod p → Vec T.d}, T.G.Polynomial u → ∀ (t : ZMod N) (m : Fin (copies N p)),
        Periodic s (dimension s (s^2) * D) B (pullTest t m.val (fun y => conj (T.F (u y)))) := by
  classical
  choose B hb hp using fun T : S =>
    pull (T := T.val) (hg _ T.property).2.1 (hg _ T.property).1 (hg _ T.property).2.2
  refine ⟨8 + ∑ a : S, B a,le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hb a),?_⟩
  intro T hT N p _ _ u hu t m
  have h := Finset.single_le_sum (s := Finset.univ) (f := B) (fun a _ => hb a)
    (Finset.mem_univ (⟨T,hT⟩ : S))
  exact (hp ⟨T,hT⟩ hu t m).weaken (h.trans (le_add_of_nonneg_left (by norm_num)))

lemma dyadic_blocks (hs : 2 ≤ s) (pull : PullBlocks s) (h : BlocksPrime s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ B : ℝ, 1 ≤ B ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), eps n ≤ δ/2048 →
        ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ U s f →
          ∃ g, Periodic s (dimension s (s^2) * (C*n^(s-2))) B g ∧ eps (C*n) ≤ corr f g := by
  obtain ⟨C,hC,hprime⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨S,P,hS,hP⟩ := hprime n hn
  obtain ⟨B,hB,hpull⟩ := uniform_blocks pull hS
  refine ⟨B,(by norm_num : (1:ℝ) ≤ 8).trans hB,?_⟩
  intro N _ δ hd f hf hu
  have hp : Nil.PrimeBound s (From S) P (δ/2048) (eps (C*n)) := by
    intro p _ hp hge f' hf' hu'
    obtain ⟨T,hT,u,hu,hcorr⟩ := hP p hp hge f' hf' (hd.trans hu')
    obtain ⟨L,_,hl⟩ := (hS _ hT).2.2
    exact ⟨_,⟨T,hT,u,hu,rfl⟩,fun x => by rw [Complex.norm_conj];exact hl.1 _,hcorr⟩
  let D := dimension s (s^2) * (C*n^(s-2))
  have hD : 1 ≤ D := Nat.mul_pos (dimension_pos _ _) (Nat.mul_pos hC (by positivity))
  have hblock (p : ℕ) (hpp : Nat.Prime p) (_ : P ≤ p) (_ : 8*N ≤ p)
      (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ) (hg : From S p g)
      (_ : ∀ x, ‖g x‖ ≤ 1) : Periodic s D B (pullTest t m.val g) := by
    let _ : NeZero p := ⟨hpp.ne_zero⟩
    obtain ⟨T,hT,u,hpoly,rfl⟩ := hg
    exact hpull T hT hpoly t m
  obtain ⟨g,hg,_,hcg⟩ := Nil.transfer hs hp (Periodic s D B)
    (fun _ => character hs hD hB) hblock hf hu
  have hl : eps (C*n) ≤ eps n := eps_le (Nat.le_mul_of_pos_left n hC)
  have hz := eps_pos n
  exact ⟨g,hg,(le_min (hl.trans (by linarith)) le_rfl).trans hcg⟩

theorem exact_upper_of_blocks (hs : 2 ≤ s) (pull : PullBlocks s) (h : BlocksPrime s) :
    Goal.ExactUpper s := by
  obtain ⟨C,hC,hp⟩ := dyadic_blocks hs pull h
  obtain ⟨E,hE,scale⟩ := scale_exact (dimension s (s^2) * C) C 1 (s-2) hC le_rfl
  have aux (δ : ℝ) :
      ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : ℕ) [NeZero N], 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ U s f →
        ∃ D : ℕ, (D:ℝ) ≤ E*(Real.logb 2 (2/δ))^(s-2) ∧
          ∃ g, Periodic s D B g ∧ (δ/2)^E ≤ corr f g := by
    by_cases hv : 0 < δ ∧ δ ≤ 1
    · obtain ⟨n,hn,hd,hdim,hcorr⟩ := scale δ hv.1 hv.2
      rw [pow_one] at hd
      rw [Nat.mul_assoc] at hdim
      obtain ⟨B,hB,hN⟩ := hp n hn
      refine ⟨B,hB,?_⟩
      intro N _ _ _ f hf hu
      obtain ⟨g,hg,hc⟩ := hN N δ hd f hf hu
      exact ⟨_,hdim,g,hg,hcorr.trans hc⟩
    exact ⟨1,le_rfl,fun _ _ ha hb => (hv ⟨ha,hb⟩).elim⟩
  choose B hB hN using aux
  refine ⟨E,B,hE,hB,?_⟩
  intro N _ δ hδ f hf hU
  obtain ⟨D,hD,g,hg,hc⟩ := hN δ N hδ (hU.trans (U_one_bound s hf)) f hf hU
  obtain ⟨d,hd,G,hk,hg',a,ha,F,L,hL,hb,hl,hw,he⟩ := hg.realize (zero_le_one.trans (hB δ)) hc
  exact ⟨d,(Nat.cast_le.mpr hd).trans hD,G,hk,hg',a,ha,by simp,F,L,hL,hb,hl,hw,by simp,he⟩

#print axioms uniform_blocks
#print axioms dyadic_blocks
#print axioms exact_upper_of_blocks
end Cyclic.Orders.Nil.Transfer
end
