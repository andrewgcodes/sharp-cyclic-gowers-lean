import OrdersRecloseSelection
import OrdersControlExactFourWrap
import OrdersMomentsExactFourDefs

/-! A nonzero residue multiplied by a random scalar
falls into the short centered interval with probability
at most one dyadic unit of the requested precision. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open scoped Matrix
open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
variable {d n p : ℕ} {I : Type} {a : I → Fin d → ℤ}
open Sharp (eps)
open Cube (pr)
variable {b : ℕ} [Fact (Nat.Prime p)]


lemma small_arc (hp : 2^(n+3) ≤ p) {a : ZMod p} (ha : a ≠ 0) :
    pr (fun x => |center (x*a)| ≤ eps (n+3)) ≤ eps (n+1) := by
  let R := (p:ℝ)*eps (n+3)
  have hr : 1 ≤ R := by
    rw [show R = (p:ℝ)*eps (n+3) from rfl,eps,mul_one_div,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hp
  let S := univ.filter fun x : ZMod p => |center (x*a)| ≤ eps (n+3)
  have hc : S.card ≤ (Icc ⌈-R⌉ ⌊R⌋).card := by
    apply card_le_card_of_injOn (fun x => rep (x*a))
    · intro x hx
      change rep (x*a) ∈ Icc ⌈-R⌉ ⌊R⌋
      rw [mem_Icc,Int.ceil_le,Int.le_floor,← abs_le,rep_real,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg p)]
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (Nat.cast_nonneg _)
    intro x _ y _ he
    have ht := congrArg (fun z : ℤ => (z:ZMod p)) he
    simp only [rep_cast] at ht
    exact mul_right_cancel₀ ha ht
  have hm := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans
    (CenterGuard.count_interval (by linarith : -R ≤ R))
  rw [Gowers.pr_expect,expect_eq_sum_div_card,sum_boole,card_univ,ZMod.card,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))]
  refine hm.trans ?_
  have hh : eps (n+1)*(p:ℝ) = 4*R := by
    unfold R eps
    rw [pow_add,pow_add]
    field_simp
    ring
  rw [hh]
  linarith

lemma multi_arc (hp : 2^(n+3) ≤ p) {a : ZMod p} (ha : a ≠ 0) (b : ℕ) :
    pr (fun x : Fin b → ZMod p => ∀ i, |center (x i*a)| ≤ eps (n+3)) ≤
      eps ((n+1)*b) := by
  rw [Response.pr_all (fun (_ : Fin b) x => |center (x*a)| ≤ eps (n+3)),
    prod_const,card_univ,Fintype.card_fin]
  have h := small_arc hp ha
  rw [eps_pow]
  exact pow_le_pow_left₀ (Cube.pr_range _).1 h _

#print axioms small_arc
#print axioms multi_arc

end Cyclic.Orders.Joint.Reclose
end
