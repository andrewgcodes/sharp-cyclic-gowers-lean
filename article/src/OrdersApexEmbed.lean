import OrdersApexEmbedProduct
import OrdersUnit
import OrdersControlTransferBlock

/-! Apply the binomial representation separately to the bounded
factors. The dimension then grows linearly in the number of factors,
and a single extension works uniformly for all bounded readouts. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units
open Interleaved
set_option autoImplicit false

lemma factor_embed {d s : ℕ} (G : Model d) (hk : G.step = s-1) (hd : d ≤ 1+(s-1)*(s^2)) :
    ∃ (e : ℕ) (K : Model e), K.step = s-1 ∧ e ≤ Transfer.dimension s (s^2) ∧
      K.Rationality 1 ∧ K.PresentationHeight 1 ∧
      ∃ (π : G.Hom K) (L : Vec e → Vec d), Tri.Retraction π L := by
  have h := Bin.representation G
  refine ⟨_,h.model,h.step.trans hk,?_,h.heights.1,h.heights.2,h.hom,h.left,h.retraction⟩
  refine (Tri.dim_le _).trans (Nat.pow_le_pow_left ((Bin.index_card G).trans ?_) 2)
  rw [hk]
  exact Nat.pow_le_pow_left (by omega) _

theorem product_embed {s n : ℕ} [NeZero n] (_hs : 2 ≤ s)
    {d : Fin n → ℕ} (J : ∀ i, Model (d i))
    (hj : ∀ i, (J i).step = s-1 ∧ d i ≤ 1+(s-1)*(s^2)) :
    ∃ (e : ℕ) (K : Model e), K.step = s-1 ∧ e ≤ Transfer.dimension s (s^2) * n ∧
      K.Rationality 1 ∧ K.PresentationHeight 1 ∧
      ∃ π : (model J).Hom K, ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧
        ∀ F, (model J).Decoder 1 L F → ∃ A, K.Decoder 1 B A ∧ ∀ x, A (π.toFun x) = F x := by
  choose e K hk he hr hp π T hT using fun i => factor_embed (J i) (hj i).1 (hj i).2
  have hdim : dim e ≤ Transfer.dimension s (s^2) * n := by
    rw [dim_eq]
    refine (Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  obtain ⟨hr',hp'⟩ := unit_heights K hr hp
  have hstep : (model K).step = s-1 := step_const K hk
  obtain ⟨C,hC⟩ := (product_retraction J K π T hT).inverse_lip
  refine ⟨_,model K,hstep,hdim,hr',hp',mapHom J K π,?_⟩
  intro L hL
  refine ⟨Real.sqrt 2 * (L*C),by positivity,fun F hF => ?_⟩
  apply (model K).extend_decoder (mapHom J K π).toFun F (by positivity) hF.1
  intro x y
  rw [mul_assoc]
  exact (hF.2 x y).trans (mul_le_mul_of_nonneg_left (hC x y) hL)

#print axioms factor_embed
#print axioms product_embed
end Cyclic.Orders.Nil.Units
end
