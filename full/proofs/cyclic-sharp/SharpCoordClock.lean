import SharpObstructionClockDefs
import SharpCoordFree

/-! On the zero-clock subgroup of the suspension, evaluation at a
fixed real time is multiplicative. Its coordinate map is linear on
the ambient vector space, so it commutes with the polynomial logarithm. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord
open Control.Period (H key)
set_option autoImplicit false
variable {e : ℕ} (J : Model e)

lemma tick_coord (x : Vec (Control.Period.dim J)) : tick J x = x (key J .T) := rfl

lemma tick_weight : (H J).w (key J .T) = 1 := Control.Period.weight_key J .T

def tickLin : Vec (Control.Period.dim J) →ₗ[ℝ] ℝ where
  toFun := tick J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tickLin_apply (x : Vec (Control.Period.dim J)) : tickLin J x = tick J x := rfl

def atTimeLin (t : ℝ) : Vec (Control.Period.dim J) →ₗ[ℝ] Vec e where
  toFun := atTime J t
  map_add' x y := by
    funext i
    by_cases h : 2 ≤ J.w i <;> by_cases h' : 3 ≤ J.w i <;>
      simp [atTime,Control.Period.Jet.value,Control.Period.read,h,h'] <;> ring
  map_smul' r x := by
    funext i
    by_cases h : 2 ≤ J.w i <;> by_cases h' : 3 ≤ J.w i <;>
      simp [atTime,Control.Period.Jet.value,Control.Period.read,h,h'] <;> ring

lemma atTimeLin_apply (t : ℝ) (x : Vec (Control.Period.dim J)) :
    atTimeLin J t x = atTime J t x := rfl

lemma tick_exp (x : Vec (Control.Period.dim J)) : tick J ((H J).exp x) = tick J x :=
  exp_weight_one (H J) x _ (tick_weight J)

lemma tick_log (x : Vec (Control.Period.dim J)) : tick J ((H J).log x) = tick J x :=
  log_weight_one (H J) x _ (tick_weight J)

lemma tick_mul (x y : Vec (Control.Period.dim J)) :
    tick J ((H J).mul x y) = tick J x + tick J y := by
  rw [tick,Control.Period.read_mul]
  rfl

lemma atTime_shift (t : ℝ) (x y : Vec (Control.Period.dim J)) :
    atTime J t ((H J).mul x y) = J.mul (atTime J (t+tick J y) x) (atTime J t y) := by
  rw [atTime,Control.Period.read_mul,Control.Period.Jet.op_value]
  rfl

lemma atTime_mul (t : ℝ) (x y : Vec (Control.Period.dim J)) (hy : tick J y = 0) :
    atTime J t ((H J).mul x y) = J.mul (atTime J t x) (atTime J t y) := by
  rw [atTime_shift,hy,add_zero]

lemma atTime_pow (t : ℝ) {x : Vec (Control.Period.dim J)} (hx : tick J x = 0) (n : ℕ) :
    atTime J t ((H J).pow x n) = J.pow (atTime J t x) n := by
  induction n with
  | zero => exact map_zero (atTimeLin J t)
  | succ n ih => rw [Model.pow_succ,atTime_mul J t _ x hx,ih,J.pow_succ]

theorem atTime_log (t : ℝ) {x : Vec (Control.Period.dim J)} (hx : tick J x = 0) :
    atTime J t ((H J).log x) = J.log (atTime J t x) := by
  rw [← atTimeLin_apply,Model.log,map_add,map_sub,map_smul,map_smul,map_smul]
  simp only [atTimeLin_apply,atTime_pow J t hx,Model.log]

theorem atTime_exp (t : ℝ) {x : Vec (Control.Period.dim J)} (hx : tick J x = 0) :
    atTime J t ((H J).exp x) = J.exp (atTime J t x) := by
  apply J.log_injective
  rw [← atTime_log J t ((tick_exp J x).trans hx),Model.log_exp,Model.log_exp]

#print axioms tick_weight
#print axioms tick_exp
#print axioms tick_log
#print axioms atTimeLin
#print axioms atTime_exp
#print axioms atTime_log
end Cyclic.Sharp.Obstruction
