import OrdersGowersQualitativeEmbed
import SharpBalanceCover
import CoordDecoder

/-! A menu on a single fixed presentation. Conjugate the centers of the
net since the old inverse theorems put no conjugation on the readout. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Legacy
open Finset
open scoped BigOperators Classical ComplexConjugate
set_option autoImplicit false
variable {d s : ℕ}

theorem net (G : Coord.Model d) (hw : ∀ i, G.w i ≤ s-1) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (Entry s), ∀ (p : ℕ) [NeZero p] (a : Vec d), G.Linear p a →
      ∀ (F : Vec d → ℂ) (A L : ℝ), 0 ≤ A → 0 ≤ L → A+L ≤ 1 → G.Decoder A L F →
      ∃ B ∈ S, ∃ g : Cycle B.model p, ∀ x : ZMod p,
        ‖F (G.orbit a x) - conj (B.term g x)‖ ≤ ε := by
  obtain ⟨T,ht,hT⟩ := Sharp.Balance.finite_cover (X := G.Space) he
  let B : ↥T → Entry s := fun t =>
    entry G hw ⟨fun x => conj (t.val x),Complex.continuous_conj.comp t.val.continuous⟩
      (fun x => by
        change ‖conj _‖ ≤ 1
        rw [Complex.norm_conj]
        exact ht _ t.property x)
  refine ⟨T.attach.image B,?_⟩
  intro p _ a ha F A L hA hL hsum hF
  obtain ⟨u,hu,hb,hl⟩ := hF.quotient hL
  have hu' (x) : ‖u x‖ ≤ 1 := (hb x).trans (by linarith)
  have hl' : LipschitzWith 1 u :=
    hl.weaken (by change L ≤ (1:ℝ); linarith)
  obtain ⟨v,hv,hv'⟩ := hT ⟨u,hl.continuous⟩ hu' hl'
  obtain ⟨g,hg⟩ := Sharp.Balance.cycle_of_linear ha
  refine ⟨B ⟨v,hv⟩,mem_image_of_mem _ (mem_attach ..),cycle G hw g,fun x => ?_⟩
  change ‖F _ - conj (conj (v (G.project (g.rep x))))‖ ≤ ε
  rw [Complex.conj_conj,G.project_eq.mpr (hg x),← hu]
  exact hv' _

theorem net_bound {p : ℕ} [NeZero p] {η : ℝ} {f v : ZMod p → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (h : η ≤ ‖𝔼 x, f x * v x‖)
    (B : Entry s) (g : Cycle B.model p) (he : ∀ x, ‖v x - conj (B.term g x)‖ ≤ η/2) :
    η/2 ≤ ‖Regular.correlation f (B.term g)‖ := by
  let z := 𝔼 x, f x * v x
  have hdiff : ‖z - Regular.correlation f (B.term g)‖ ≤ η/2 := by
    unfold z Regular.correlation
    rw [← expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply expect_le univ_nonempty
    intro x _
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (he x)
  change η ≤ ‖z‖ at h
  linarith [norm_sub_norm_le z (Regular.correlation f (B.term g))]

#print axioms net
#print axioms net_bound
end Cyclic.Orders.Nil.Balance.Legacy
end
