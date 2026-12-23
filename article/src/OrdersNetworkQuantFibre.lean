import OrdersNetworkQuantChange

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Cyclic.Gowers (e)

variable {p : ℕ} [NeZero p] {M : ℝ} {F : Vec d → ℝ} {x : Vec d} {q : ℝ}
    {J E : Coeff (clock G)}

lemma at_phase (hJ : Whole (clock G) J)
    (hr : ∀ v, read (clock G) (E+J) ((clock G).inv v) = p * v 0 * F (tail v))
    (hq : ∃ n : ℤ, (p:ℝ)*q=n) (hf : ∃ l : ℤ, q - F x = l) (y : ZMod p)
    {z} (he : (group (clock G)).EquivMod ((raw (clock G)).decode z)
      ((lift (clock G) J hJ).toFun (join (tick y) x)))
    (ht : tail (base (clock G) z) = x) :
    e (phase (clock G) E z) = e (q*y.val) := by
  have hb := base_equiv (clock G) (x:=z) (y:=graph (clock G) J (join (tick y) x)) he
  rw [graph_base,clock_equiv,join_zero] at hb
  rw [phase_eq (clock G) hJ E he,hr,ht]
  exact evaluate y hq hf hb.1

lemma local_fibre (hG : G.ChartBound M) (hm : 2 ≤ M) (hx : ‖x‖ ≤ M)
    (hJ : Whole (clock G) J) (hE : ∀ a, |E a| ≤ 1)
    (hr : ∀ v, read (clock G) (E+J) ((clock G).inv v) = p * v 0 * F (tail v))
    (hq : ∃ n : ℤ, (p:ℝ)*q=n) (hf : ∃ l : ℤ, q - F x = l) (y y' : ZMod p)
    {u : Vec (dim (clock G))} (hu : ‖u‖ < 1)
    (he : (group (clock G)).EquivMod
      ((raw (clock G)).decode (op (clock G) u (graph (clock G) J (join (tick y) x))))
      ((lift (clock G) J hJ).toFun (join (tick y') x))) :
    |(e (q*y.val)).re - (e (q*y'.val)).re| ≤ rate (clock G) (M^(G.step+2)) * ‖u‖ := by
  let L := clock G
  let z := graph L J (join (tick y) x)
  have hbase : base L z = join (tick y) x := graph_base _ _ _
  have hb := base_equiv L (x:=op L u z) (y:=graph L J (join (tick y') x)) he
  rw [base_op,hbase,graph_base] at hb
  have hsmall := (base_norm L u).trans_lt hu
  have ha := (align G y' x hsmall hb).1
  have ht : tail (base L (op L u z)) = x := by rw [base_op,hbase]; exact ha
  have hv := clock_inverse_small G hG hm x hx _ (tick_le y) _ hsmall ha
  have h₀ := at_phase G hJ hr hq hf y (z:=z) (.refl _) (by rw [hbase,tail_join])
  have h₁ := at_phase G hJ hr hq hf y' he ht
  rw [← h₀,← h₁,abs_sub_comm]
  apply phase_bound L (one_le_pow₀ hG.one) hE
  · rw [base_op,hbase]; exact hv.1
  · rw [hbase]; exact hv.2.1
  · rw [base_op,hbase]; exact hv.2.2.trans (base_norm L u)

def cost (M : ℝ) :=
  rate (clock G) (M^(G.step+2)) * (M * M^((group (clock G)).step+2))

lemma cost_one (hm : 1 ≤ M) : 1 ≤ cost G M :=
  one_le_mul_of_one_le_of_one_le (rate_one _ (one_le_pow₀ hm))
    (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hm))

lemma rate_two {R : ℝ} (hr : 1 ≤ R) : 2 ≤ rate G R := by
  have hd : 1 ≤ (d:ℝ)+1 := by simp
  exact (show (2:ℝ) ≤ 8 by norm_num).trans (le_mul_of_one_le_right (by norm_num)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hd)
      (one_le_pow₀ (by linarith))))

theorem fibre (hg : G.ChartBound M) (hm : 2 ≤ M) (hx : ‖x‖ ≤ M)
    (hl : (group (clock G)).ChartBound M)
    (hen : ∀ u, ‖u‖ ≤ 1 → ‖(raw (clock G)).encode u‖ ≤ M * ‖u‖)
    (hJ : Whole (clock G) J) (hE : ∀ a, |E a| ≤ 1)
    (hr : ∀ v, read (clock G) (E+J) ((clock G).inv v) = p * v 0 * F (tail v))
    (hq : ∃ n : ℤ, (p:ℝ)*q=n) (hf : ∃ l : ℤ, q - F x = l) (y y' : ZMod p) :
    |(e (q*y.val)).re - (e (q*y'.val)).re| ≤ cost G M *
      (group (clock G)).dist ((lift (clock G) J hJ).toFun (join (tick y) x))
        ((lift (clock G) J hJ).toFun (join (tick y') x)) := by
  let L := clock G
  let S := group L
  let t := fun b : ZMod p => (lift L J hJ).toFun (join (tick b) x)
  let δ := S.dist (t y) (t y')
  let C := M^(S.step+2)
  have hp := zero_le_one.trans hg.one
  have hδ : 0 ≤ δ := S.dist_nonneg _ _
  have hC : 0 ≤ C := pow_nonneg hp _
  rw [cost,mul_assoc (rate _ _),mul_assoc M]
  by_cases hs : M * (C * δ) < 1
  · have hsmall := (le_mul_of_one_le_left (mul_nonneg hC hδ) hg.one).trans_lt hs
    obtain ⟨b,hb,hb'⟩ := hl.stepBound.displacement (x:=t y) (y:=t y') hsmall
    have he := (hen b (hb'.trans hsmall.le)).trans (mul_le_mul_of_nonneg_left hb' hp)
    refine (local_fibre G hg hm hx hJ hE hr hq hf y y' (he.trans_lt hs) ?_).trans
      (mul_le_mul_of_nonneg_left he (zero_le_one.trans (rate_one _ (one_le_pow₀ hg.one))))
    change S.EquivMod ((raw L).decode ((raw L).mul ((raw L).encode b)
      (graph L J (join (tick y) x)))) (t y')
    rw [Raw.decode_mul,Raw.decode_encode]
    exact hb
  · have hu (a : ℝ) : |(e a).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (by simp [e,Complex.norm_exp])
    apply (abs_sub _ _).trans
    exact (add_le_add (hu _) (hu _)).trans (by
      rw [show (1:ℝ)+1 = 2 by norm_num]
      exact (rate_two L (one_le_pow₀ hg.one)).trans
        (le_mul_of_one_le_right (by unfold rate; positivity) (not_lt.mp hs)))

#print axioms at_phase
#print axioms fibre

end Cyclic.Orders.Nil.Quant
end
