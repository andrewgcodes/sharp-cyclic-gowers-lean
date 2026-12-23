import OrdersShortBCHCentral

/-! The rational bracket on a subspace whose commutators lie in a
central rational subspace. The formulas hold for both slots without
any assumption that the first subspace is closed under multiplication. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}
variable (G) {U N : Submodule ℚ (VecQ d)}
    (hN : G.Central N)
    (hU : ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N)

lemma exp_comm_swap (x y : Vec d) :
    G.mul (G.exp x) (G.exp y) =
      G.mul (G.comm (G.exp x) (G.exp y)) (G.mul (G.exp y) (G.exp x)) := by
  rw [comm,G.assoc,G.inv_mul,G.mul_zero]

include hN hU

theorem comm_bilinear {x : Vec d} (hx : x ∈ realSpace U) (y : Vec d) :
    G.log (G.comm (G.exp x) (G.exp y)) = extendC G.bracketQ x y := by
  have hz := hU (G.exp x) (G.exp y) (by rwa [G.log_exp])
  exact (G.central_bracket (fun w => hN w _ hz) rfl).symm

theorem bracket_real_mem {x : Vec d} (hx : x ∈ realSpace U) (y : Vec d) :
    extendC G.bracketQ x y ∈ realSpace N := by
  rw [← G.comm_bilinear hN hU hx y]
  exact hU (G.exp x) (G.exp y) (by rwa [G.log_exp])

theorem bracket_mem {x : VecQ d} (hx : x ∈ U) (y : VecQ d) :
    G.bracketQ x y ∈ N := by
  rw [← realQ_mem_realSpace_iff,← extendC_apply]
  exact G.bracket_real_mem hN hU (realSpace_mem hx) (realQ y)

theorem bch {x : Vec d} (hx : x ∈ realSpace U) (y : Vec d) :
    G.mul (G.exp x) (G.exp y) = G.mul (G.exp (x+y)) (G.exp ((1/2:ℝ) • extendC G.bracketQ x y)) :=
  G.central_bch (fun w => hN w _ (G.bracket_real_mem hN hU hx y)) (G.comm_bilinear hN hU hx y)

theorem log_bch {x : Vec d} (hx : x ∈ realSpace U) (y : Vec d) :
    G.logMul x y = x+y+(1/2:ℝ) • extendC G.bracketQ x y :=
  (G.central_terms (fun w => hN w _ (G.bracket_real_mem hN hU hx y))
    (G.comm_bilinear hN hU hx y)).1

theorem swap_exp {x : Vec d} (hx : x ∈ realSpace U) (y : Vec d) :
    G.mul (G.exp x) (G.exp y) =
      G.mul (G.exp (extendC G.bracketQ x y)) (G.mul (G.exp y) (G.exp x)) := by
  rw [← G.comm_bilinear hN hU hx y,G.exp_log]
  exact G.exp_comm_swap x y

theorem bch_right (x : Vec d) {y : Vec d} (hy : y ∈ realSpace U) :
    G.mul (G.exp x) (G.exp y) = G.mul (G.exp (x+y)) (G.exp ((1/2:ℝ) • extendC G.bracketQ x y)) := by
  let z := extendC G.bracketQ y x
  have hz : z ∈ realSpace N := G.bracket_real_mem hN hU hy x
  have he := G.swap_exp hN hU hy x
  rw [G.bch hN hU hy x,add_comm y x] at he
  rw [G.bracket_skew x y]
  change G.mul (G.exp x) (G.exp y) = G.mul (G.exp (x+y)) (G.exp ((1/2:ℝ) • -z))
  have hm : G.mul (G.exp z) (G.mul (G.exp x) (G.exp y)) =
      G.mul (G.exp (x+y)) (G.exp ((1/2:ℝ) • z)) := he.symm
  rw [← G.inv_mul_cancel (G.exp z) (G.mul (G.exp x) (G.exp y)),hm,
    ← G.assoc,← G.exp_neg,← hN _ _ ((realSpace N).neg_mem hz),G.assoc,smul_neg]
  congr 1
  rw [show -z = (-1:ℝ) • z by rw [neg_one_smul],← G.exp_line,← neg_smul]
  norm_num

#print axioms comm_bilinear
#print axioms bracket_mem
#print axioms bch
#print axioms swap_exp
#print axioms bch_right
end Cyclic.Orders.Nil.Model
end
