import OrdersControlExactFourMetric

/-! The quotient estimate, uniform over all integral parts of the
coefficients. There is no summation over cells or over carries. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

theorem Stable.mono {p r : ℕ} {u : ZMod p → Vec r} {w : ZMod p → ℂ} {B R : ℝ}
    (h : Stable B u w) (hr : B ≤ R) : Stable R u w := by
  refine ⟨h.1,fun x => (h.2.1 x).trans hr,h.2.2.1,fun x y z hz => ?_⟩
  obtain ⟨ha,hb⟩ := h.2.2.2 x y z hz
  have hc := mul_le_mul_of_nonneg_right hr (norm_nonneg z)
  exact ⟨ha.trans hc,hb.imp_right (fun h' => h'.trans hc)⟩

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

theorem quotient_estimate :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {r p : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
      {S : Shape r Y} {f : Op r Y} (h : Action S f)
      {u : ZMod p → Vec r} {w : ZMod p → ℂ} {R : ℝ}, 16 ≤ R →
      (Fintype.card (Row r Y) : ℝ) ≤ R → (S.pat.dim 1 : ℝ) ≤ R → Stable R u w →
      ∀ F, h.Error R F → ∀ a b,
        ‖signal u w F a - signal u w F b‖ ≤
          R^C * (S.pat.model 1).dist (h.point (u a)) (h.point (u b)) := by
  obtain ⟨c,hc,H⟩ := Pattern.displace
  refine ⟨8+(3+c),by omega,?_⟩
  intro r p Y _ _ S f h u w R hR hcard hdim hs F hF a b
  let d := (S.pat.model 1).dist (h.point (u a)) (h.point (u b))
  have hd : 0 ≤ d := Nil.Model.dist_nonneg ..
  have hp : 1 ≤ R := by linarith
  by_cases hl : d ≤ (R^c)⁻¹
  · obtain ⟨A,Λ,ha,hl',hi,hδ,he⟩ := H S.pat (by linarith : 2 ≤ R) hdim hcard
      (h.point (u a)) (h.point (u b)) le_rfl hl
    rw [h.matrix,h.matrix] at he
    obtain ⟨z,hz,hi',hclose⟩ := h.aligned_column hp hcard (hs.2.1 a) ha
      (by positivity : 0 ≤ R^c*d) hδ hl' hi he
    exact (h.aligned_estimate hR hs F hF a b (by positivity) z hz hi' hclose).trans_eq
      (by rw [pow_add R 8,pow_add R 3];simp only [mul_assoc];rfl)
  have hh : 1 < R^c * d := by
    rw [← one_div] at hl
    exact (mul_comm d (R^c)) ▸ ((div_lt_iff₀ (by positivity : 0 < R^c)).mp (lt_of_not_ge hl))
  have he : 2 ≤ R^8*R^3 :=
    (le_trans (by linarith : 2 ≤ R) (le_self_pow₀ hp (by decide : 8 ≠ 0))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp))
  apply (norm_sub_le_of_le (signal_unit hs F a) (signal_unit hs F b)).trans
  change _ ≤ _ * d
  rw [pow_add R 8,pow_add R 3,← mul_assoc, mul_assoc (R^8 * R^3)]
  exact le_trans (by norm_num : (1:ℝ)+1 ≤ 2) (he.trans
    (le_mul_of_one_le_right (by positivity) hh.le))

#print axioms quotient_estimate
end Primitive
end Cyclic.Orders.NearFour.Exact
end
