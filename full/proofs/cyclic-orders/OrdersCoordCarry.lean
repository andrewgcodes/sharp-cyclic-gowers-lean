import OrdersCoordTrunc
import OrdersShortQuantRaw
import OrdersPartnersCard

/-! Integer coefficients for right lattice changes. The binomial
translation matrix is integral and strictly lowers degree after
subtracting the identity on the top layer. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Carry
open Nil Nil.Bin Finset
open scoped Classical
set_option autoImplicit false
variable {d e L M : ℕ} {G : Model d}

def lower (G : Model d) (a : Index G) : Vec d → ℝ :=
  if grade G a < G.step then mon a.val else fun _ => 0

lemma lower_form (G : Model d) (a : Index G) : Form G (G.step-1) (lower G a) := by
  unfold lower
  split
  · rename_i h
    exact (Form.monomial G a.val).mono (Nat.le_sub_one_of_lt h)
  exact .const _

lemma size (hd : d ≤ M) (hm : 2 ≤ M) (G : Model d) :
    Fintype.card (Index G) ≤ M^(2*G.step) := by
  rw [pow_mul]
  exact (index_card G).trans (Nat.pow_le_pow_left (by nlinarith) _)

private lemma rho_size (hd : d ≤ M) (hm : 2 ≤ M) (h : G.ChartBound ((2:ℝ)^M))
    {γ : Vec d} (hγ : ‖γ‖ ≤ (2:ℝ)^M) (a b : Index G) :
    |rho G γ a b| + 1 ≤ (2:ℝ)^(M^(4*rawExp G.step+2)) := by
  have htwo : (1:ℝ) ≤ 2 := by norm_num
  have hd' : (d:ℝ)+1 ≤ (2:ℝ)^M := by
    exact_mod_cast (show d+1 ≤ 2^M from (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self)
  have h2 : (2:ℝ) ≤ (2:ℝ)^M := le_self_pow₀ htwo (by omega)
  have hbase : 2*((d:ℝ)+1)*2^M*2^M ≤ ((2:ℝ)^M)^4 := calc
    _ ≤ (2:ℝ)^M*2^M*2^M*2^M := by gcongr
    _ = _ := by ring
  have hρ := (rho_estimate h (one_le_pow₀ htwo) hγ hγ a b).1.trans
    (pow_le_pow_left₀ (by positivity) hbase _)
  generalize rawExp G.step = E at hρ ⊢
  rw [← pow_mul,← pow_mul,← mul_assoc M] at hρ
  have hE : M*4*E+1 ≤ M^(4*E+2) := by
    have ha : 4*E+1 ≤ M^(4*E+1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm _)
    rw [show 4*E+2 = (4*E+1)+1 from rfl,pow_succ]
    exact le_trans (by nlinarith) (Nat.mul_le_mul_right M ha)
  apply le_trans _ (pow_le_pow_right₀ htwo hE)
  rw [pow_succ]
  linarith [one_le_pow₀ htwo (n := M*4*E)]

/-- The multiplier on the original monomial may be dropped when it
already has lower weight, or retained to measure the full difference. -/
theorem coefficients (hd : d ≤ M) (hm : 2 ≤ M) (hc : G.ChartBound ((2:ℝ)^M))
    (b : Index G) (x γ : Vec d) (hi : integral γ) (hg : ‖γ‖ ≤ (2:ℝ)^M)
    (s : ℤ) (hs : |s| ≤ 1) (ht : grade G b = G.step → s = 1) :
    ∃ z : Index G → ℤ, (∀ a, |z a| ≤ (2:ℤ)^(M^(4*rawExp G.step+2))) ∧
      mon b.val (G.mul x γ) - (s:ℝ) * mon b.val x =
      ∑ a, (z a:ℝ) * lower G a x := by
  choose u hu using fun a => rho_integer G hi a b
  let z := fun a => u a - if a = b then s else 0
  have hz (a) : (z a:ℝ) = rho G γ a b - if a = b then (s:ℝ) else 0 := by
    simp only [z,hu,Int.cast_sub,apply_ite Int.cast,Int.cast_zero]
  refine ⟨z,?_,?_⟩
  · intro a
    have hs' : |if a = b then (s:ℝ) else 0| ≤ 1 := by
      split
      · exact_mod_cast hs
      simp
    have h : |(z a:ℝ)| ≤ (2:ℝ)^(M^(4*rawExp G.step+2)) := by
      rw [hz]
      exact (abs_sub _ _).trans
        ((add_le_add le_rfl hs').trans (rho_size hd hm hc hg a b))
    exact_mod_cast h
  have hz' (a) (ha : ¬ grade G a < G.step) : (z a:ℝ) = 0 := by
    have hb : grade G b ≤ G.step := b.property
    rw [hz,gap G (G.level_one γ) a b (by omega)]
    by_cases hab : a = b
    · subst a
      simp [ht (by omega)]
    simp [hab]
  have hdrop (a) : (z a:ℝ) * lower G a x = (z a:ℝ) * mon a.val x := by
    by_cases ha : grade G a < G.step
    · simp [lower,ha]
    simp [hz' a ha]
  change translated G γ b x - _ = _
  rw [column G γ b x]
  simp only [hdrop]
  simp only [hz,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  simp

#print axioms coefficients
end Cyclic.Orders.Agreement.Carry
