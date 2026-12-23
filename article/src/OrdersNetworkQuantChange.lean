import OrdersNetworkQuantBounds
import OrdersNetworkQuantRound
import OrdersCoordQuantLocal

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Cyclic.Gowers (e chi)

def rate (R : ℝ) := (8:ℝ) * (((d:ℝ)+1)^G.step * ((d:ℝ)+1) * (2*R)^G.step)

lemma rate_one {R : ℝ} (hr : 1 ≤ R) : 1 ≤ rate G R := by
  have hd : 1 ≤ (d:ℝ)+1 := by simp
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hd)
      (one_le_pow₀ (by linarith)))

lemma phase_bound {R : ℝ} (hr : 1 ≤ R) {E : Coeff G} (hE : ∀ a, |E a| ≤ 1)
    (u z : Vec (dim G))
    (hx : ‖G.inv (base G (op G u z))‖ ≤ R) (hy : ‖G.inv (base G z)‖ ≤ R)
    (hd : ‖G.inv (base G (op G u z)) - G.inv (base G z)‖ ≤ ‖u‖) :
    |(e (phase G E (op G u z))).re - (e (phase G E z)).re| ≤ rate G R * ‖u‖ := by
  apply (real_change _ _).trans
  rw [phase_change,rate,mul_assoc 8]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [read,← sum_sub_distrib,← sum_add_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  have hp := zero_le_one.trans hr
  let L := ((d:ℝ)+1) * (2*R)^G.step * ‖u‖
  apply le_trans (b:=∑ _ : Index G, L)
  · refine sum_le_sum fun a _ => (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    obtain ⟨hm,hs⟩ := mon_estimate G hr hx hy a
    have ha := (mul_le_of_le_one_left (abs_nonneg _) (hE a)).trans
      (hs.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    exact (add_le_add ha (mul_le_mul (coeff_bound G u _) hm (abs_nonneg _) (norm_nonneg _))).trans_eq
      (by unfold L; ring)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hcard : (Fintype.card (Index G) : ℝ) ≤ ((d:ℝ)+1)^G.step := by exact_mod_cast index_card G
  exact (mul_le_mul_of_nonneg_right hcard (by unfold L; positivity : 0 ≤ L)).trans_eq
    (by unfold L; ring)

lemma graph_base (J x) : base G (graph G J x) = x := base_pack G _ _

variable {p : ℕ} {M : ℝ}

/-- Alignment of the perturbed representative with the original base.
Only an integral clock offset survives on a fixed fibre. -/
lemma align (y : ZMod p) (x : Vec d)
    {b : Vec (d+1)} (hb : ‖b‖ < 1) {s : ℝ}
    (he : (clock G).EquivMod ((clock G).mul b (join s x)) (join (tick y) x)) :
    tail ((clock G).mul b (join s x)) = x ∧
      (∃ l : ℤ, -((clock G).mul b (join s x)) 0 + tick y = l) := by
  rw [clock_equiv] at he
  simp only [clock_mul,tail_join,join_zero] at he ⊢
  have hz := Model.small_stabilizer he.2.symm ((norm_tail b).trans_lt hb)
  exact ⟨by rw [hz,G.zero_mul],he.1⟩

lemma clock_inverse_small (hg : G.ChartBound M) (hm : 2 ≤ M)
    (x : Vec d) (hx : ‖x‖ ≤ M) (s : ℝ) (hs : |s| ≤ 1)
    (b : Vec (d+1)) (hb : ‖b‖ < 1)
    (ha : tail ((clock G).mul b (join s x)) = x) :
    let z := (clock G).inv ((clock G).mul b (join s x))
    let v := (clock G).inv (join s x)
    ‖z‖ ≤ M^(G.step+2) ∧ ‖v‖ ≤ M^(G.step+2) ∧ ‖z-v‖ ≤ ‖b‖ := by
  have hp := zero_le_one.trans hg.one
  have hi : ‖G.inv x‖ ≤ M^(G.step+2) := by
    rw [pow_succ' M (G.step+1)]
    exact hg.inv_bound M hg.one x hx
  have he : M ≤ M^(G.step+2) := le_self_pow₀ hg.one (by omega)
  have ht : |b 0| ≤ ‖b‖ := norm_le_pi_norm b 0
  dsimp only
  rw [clock_inv,ha,clock_inv,tail_join,join_zero,clock_mul,join_zero,join_zero]
  refine ⟨norm_join (by positivity) ?_ hi,norm_join (by positivity) ?_ hi,?_⟩
  · rw [abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add (ht.trans hb.le) hs).trans
      ((by norm_num : (1:ℝ)+1 ≤ 2).trans (hm.trans he)))
  · rw [abs_neg]
    exact hs.trans (hg.one.trans he)
  rw [join_sub,sub_self,show -(b 0 + s) - -s = -(b 0) by ring]
  exact norm_join (norm_nonneg _) (by rw [abs_neg]; exact ht) (by simp)

#print axioms phase_bound
#print axioms align

end Cyclic.Orders.Nil.Quant
end
