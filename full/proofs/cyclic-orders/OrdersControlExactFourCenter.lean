import OrdersControlExactFourWrap

/-! One exceptional set controls both the loss of the guard and
every wrap by any shift in the Bohr set. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Sharp (eps)
namespace CenterGuard
open Sharp (eps)
variable {p d L : ℕ}

lemma weight_one (hL : 1 ≤ L) (U : Fin d → ZMod p) (x : ZMod p)
    (hx : ¬bad U (eps L) x) : weight U ((2:ℝ)^L) x = 1 := by
  have h : 0 ≤ 1/2 - eps L := sub_nonneg.mpr ((eps_le hL).trans (by norm_num [eps]))
  have hnorm : ‖tuple U x‖ ≤ 1/2 - eps L := by
    refine (pi_norm_le_iff_of_nonneg h).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact le_of_lt (lt_of_not_ge (fun hi => hx ⟨i,hi⟩))
  have hm : 1 ≤ (2:ℝ)^L * (1/2-‖tuple U x‖) := by
    have hh : 1/(2:ℝ)^L ≤ 1/2-‖tuple U x‖ := by unfold eps at hnorm; linarith
    rw [div_le_iff₀ (by positivity),mul_comm] at hh
    exact hh
  rw [weight,ramp,min_eq_left hm,Complex.ofReal_one]

lemma no_wrap [NeZero p] (U : Fin d → ZMod p) (x z : ZMod p)
    (hx : ¬bad U (eps L) x) (hz : Bohr U (eps L) z) (i : Fin d) :
    center (U i*(x+z)) = center (U i*x) + center (U i*z) := by
  rw [mul_add]
  apply center_add
  have hh : |center (U i*x)| < 1/2-eps L := lt_of_not_ge fun hi => hx ⟨i,hi⟩
  exact (abs_add_le _ _).trans_lt (by linarith [hz i])

theorem common [Fact (Nat.Prime p)] (hL : 2 ≤ L) (hd : d ≤ 2^L) (hp : 2^(4*L) ≤ p)
    (U : Fin d → ZMod p) :
    ∃ (w : ZMod p → ℂ) (E : ZMod p → Prop),
      Stable ((2:ℝ)^(4*L)) (tuple U) w ∧ Cube.pr E ≤ eps L ∧
      (∀ x, ‖w x - 1‖ ≤ if E x then 1 else 0) ∧
      ∀ x, ¬E x → ∀ z, Bohr U (eps (4*L)) z → ∀ i,
        center (U i*(x+z)) = center (U i*x) + center (U i*z) := by
  let B := (2:ℝ)^(4*L)
  have hb : 1 ≤ B := one_le_pow₀ (by norm_num)
  refine ⟨weight U B,bad U (eps (4*L)),stable U hb,mass hL hd hp U,
    fun x => ?_,fun x hx z hz => no_wrap U x z hx hz⟩
  split
  · rw [weight,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_le]
    have h₁ := ramp_lo (zero_le_one.trans hb) (half U x)
    have h₂ := ramp_hi B (tuple U x)
    constructor <;> linarith
  next hx => unfold B; rw [weight_one (by omega) U x hx,sub_self,norm_zero]

end CenterGuard

theorem centered_guard :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {L d p : ℕ} [Fact (Nat.Prime p)], 2 ≤ L → d ≤ 2^L →
      2^(C*L) ≤ p → ∀ U : Fin d → ZMod p,
        (∃ w : ZMod p → ℂ, Stable ((2:ℝ)^(C*L)) (fun x i => center (U i*x)) w ∧
          (𝔼 x, ‖w x - 1‖) ≤ eps L) ∧
        ∀ z, Bohr U (eps (C*L)) z → Cube.pr (fun y =>
          ¬∀ i, center (U i*(y+z)) = center (U i*y) + center (U i*z)) ≤ eps L := by
  refine ⟨4,by decide,?_⟩
  intro L d p _ hL hd hp U
  obtain ⟨w,E,hw,hE,hpoint,hshift⟩ := CenterGuard.common hL hd hp U
  refine ⟨⟨w,hw,le_trans ?_ hE⟩,fun z hz => le_trans (Cube.pr_mono ?_) hE⟩
  · rw [Gowers.pr_expect]
    exact Finset.expect_le_expect (fun x _ => hpoint x)
  intro x hx
  exact Classical.byContradiction fun hn => hx (hshift x hn z hz)

#print axioms CenterGuard.common
#print axioms centered_guard
end Cyclic.Orders.NearFour.Exact
end
