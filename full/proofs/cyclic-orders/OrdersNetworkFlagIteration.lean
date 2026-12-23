import OrdersNetworkFlagAxis

/-! The loss depends only on the number of processed coordinates.
No assumption that the packet is centred or nonempty is needed. -/

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]
namespace BoxSmooth

def loss : ℕ → ℕ
  | 0 => 0
  | k+1 => loss k * 4 + 10

lemma start {w : Fin r → ZMod p → ℝ} (hw : Valid w) (m : Array p r) :
    conv w ∅ m = m := by
  funext h ξ
  have hz (y : X p r) : select ∅ y = 0 := by funext i;simp [select]
  simp only [conv,hz,add_zero,← expect_mul,hw.total,one_mul]

theorem iterate (loc : Local) {w : Fin r → ZMod p → ℝ} (hw : Valid w)
    {f : ZMod p → ℂ} (hf : Bdd f) (P : Finset (ZMod p)) (s : Word r)
    (hl : ∀ i ∈ s, Large (w i) (P-P)) :
    (𝔼 h : X p r, ∑ ξ ∈ P, ‖hat (der f h) ξ‖^4) ^ (4^s.card) ≤
      2^(loss s.card) * massSq P (conv w s (spec f)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero,pow_one,loss,pow_zero,one_mul,start hw,massSq]
    simp only [spec,← pow_mul];exact le_rfl
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hl j (mem_insert_of_mem hj))
    have ha := step loc hf hw hi (hl i (mem_insert_self _ _))
    rw [card_insert_of_notMem hi,pow_succ 4,pow_mul,loss,pow_add,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hs 4).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num at ha ⊢;exact ha) (by positivity)

lemma all_axes (loc : Local) {w : Fin r → ZMod p → ℝ} (hw : Valid w)
    {f : ZMod p → ℂ} (hf : Bdd f) (P : Finset (ZMod p)) (hl : ∀ i, Large (w i) (P-P)) :
    (𝔼 h : X p r, ∑ ξ ∈ P, ‖hat (der f h) ξ‖^4) ^ (4^r) ≤
      2^(loss r) * massSq P (conv w univ (spec f)) := by
  simpa only [card_univ,Fintype.card_fin] using iterate loc hw hf P univ (fun i _ => hl i)

#print axioms all_axes
end BoxSmooth
end Cyclic.Orders.Flag
end
