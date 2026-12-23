import OrdersHaarPair
import OrdersDenomFrame
import OrdersDescentEdges
import OrdersDescentResidual

/-! We use the intersection of all the small-codimension ideals
inside the vertical centre. Every test returned by induction is
invariant under this one subgroup, for every affine displacement. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps Torus Z)
open MeasureTheory Module
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d k n S t : ℕ} {G : Model d} {δ : ℝ}

def edgeCost (k : ℕ) := (2*k+3)*2^k

lemma edgeCost_pos (k : ℕ) : 1 ≤ edgeCost k := by
  unfold edgeCost
  exact Nat.succ_le_of_lt (by positivity)

lemma edge_budget (k : ℕ) (hn : 2 ≤ n) :
    (((k+1:ℕ):ℝ) * ((2:ℝ)^k * (2*eps ((2*k+3)*n)))) ≤ eps n/2 := by
  have h : k+1 ≤ (2:ℕ)^k := Nat.lt_two_pow_self
  have hh : ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast h
  have hx : n + (k+k+2) ≤ (2*k+3)*n := by
    have := Nat.mul_le_mul_left (2*k+3) (show 1 ≤ n by omega)
    nlinarith
  have he := eps_le hx
  have hi := eps_pos ((2*k+3)*n)
  calc
    _ ≤ (2:ℝ)^k * (2^k * (2*eps (n+(k+k+2)))) := by gcongr
    _ = eps n / 2 := by
      rw [eps,eps,pow_add,pow_add,pow_add]
      field_simp

theorem Frame.promote (hk : 1 ≤ k) (hs : G.step = k)
    (ih : HaarAt (k-1) (edgeCost k*n) S δ) (he : 0 < δ)
    (A : Frame G (G.promotionSpace S) t) (F : G.Readout)
    (hf : ∀ x, ‖F x‖ ≤ 1) (hp : G.TopPure F)
    (hn : 2 ≤ n) (h : eps n ≤ ‖G.meanCube (k+1) F‖) :
    ∃ χ : Z t, eps (3*n) ≤ ‖G.meanCube (k+1) (A.mode F χ)‖ := by
  refine A.action.edge_promote hk F hf hn h
    (mul_nonneg (by norm_num) (eps_pos _).le) (edge_budget k hn) ?_
  intro z w v
  rw [A.action.residual_scale,mul_pow,← eps_pow,
    show (2*k+3)*n*2^k = edgeCost k*n by unfold edgeCost; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_contra! hb
  obtain ⟨W,hW,hc,g,_,hg,hg'⟩ := ih.lower hk G hs _
    (A.action.half_bound F hf z w v) (A.action.half_top F hp z w v) hb.le
  rw [A.half_cancel F z w v (G.promotion_le hW hc) g hg,norm_zero] at hg'
  exact he.not_ge hg'

#print axioms Frame.promote
end Cyclic.Orders.Nil
end
