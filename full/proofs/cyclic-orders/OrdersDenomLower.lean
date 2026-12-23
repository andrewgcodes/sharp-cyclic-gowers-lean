import OrdersDenomLowerLaw

/-! The ordered model of shifts of a multiaffine polynomial in m
blocks. There are m*r times and (r+1)^m coefficient coordinates. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

theorem pack_injective : Function.Injective (pack (m:=m) (r:=r)) :=
  Function.LeftInverse.injective (read_pack (m:=m) (r:=r))

theorem read_injective (m r : ℕ) : Function.Injective (read m r) :=
  Function.LeftInverse.injective (pack_read m r)

theorem wt_bounds (s : Slot m r) : 1 ≤ wt s ∧ wt s ≤ m+1 := by
  cases s with
  | time _ => simp [wt]
  | coeff α => simp only [wt]; have := support_le α; omega

def model (m r : ℕ) : Model (dim m r) where
  step := m+1
  w := weight m r
  positive i := (wt_bounds (order m r i)).1
  degree i := (wt_bounds (order m r i)).2
  sorted := weight_mono m r
  mul := join
  assoc := by intro x y z; simp only [join,read_pack,op_assoc]
  ordered := by
    intro x y ho
    have h := ordered (read m r x) (read m r y) fun a b ha hb =>
      ho _ _ (by rwa [read_get] at ha) (by rwa [read_get] at hb)
    simpa only [pack_read] using! h
  law := law
  mul_integral hx hy := (integral_pack _).mpr (op_integral (integral_read hx) (integral_read hy))

@[simp] theorem model_step (m r : ℕ) : (model m r).step = m+1 := rfl

@[simp] theorem model_weight (s : Slot m r) : (model m r).w (key s) = wt s := weight_key s

theorem pack_mul (g h : Elt m r) :
    (model m r).mul (pack g) (pack h) = pack (op g h) := by
  change join _ _ = _
  rw [join,read_pack,read_pack]

@[simp] theorem read_mul (m r : ℕ) (x y : Vec (dim m r)) :
    read m r ((model m r).mul x y) = op (read m r x) (read m r y) := read_pack _

@[simp] theorem time_mul (m r : ℕ) (x y : Vec (dim m r)) :
    time m r ((model m r).mul x y) = time m r x + time m r y := by
  rw [time,read_mul]; rfl

theorem time_integral (m r : ℕ) {x : Vec (dim m r)} (hx : integral x) :
    integral (time m r x) := (integral_read hx).1

theorem eval_mul (m r : ℕ) (x y : Vec (dim m r)) (u : Vec (m*r)) :
    eval (read m r ((model m r).mul x y)).c u =
      eval (read m r x).c (u + time m r y) + eval (read m r y).c u := by
  rw [read_mul,eval_op]
  rfl

@[simp] theorem read_center (m r : ℕ) (t : ℝ) :
    read m r (center m r t) = ⟨0,Pi.single (botLabel m r) t⟩ := read_pack _

@[simp] theorem time_center (m r : ℕ) (t : ℝ) : time m r (center m r t) = 0 := by
  rw [time,read_center]

@[simp] theorem eval_center (m r : ℕ) (t : ℝ) (x : Vec (m*r)) :
    eval (read m r (center m r t)).c x = t := by
  simp [read_center,eval,shift,Pi.single_apply,ite_mul]

theorem center_axis (m r : ℕ) (t : ℝ) :
    center m r t = axis (key (.coeff (botLabel m r))) t := by
  funext i; revert i
  refine keys ?_
  intro s
  rw [center,pack_key,axis]
  cases s <;> simp [get,Pi.single_apply,key_injective.eq_iff]

theorem center_level (m r : ℕ) (t : ℝ) : (model m r).level (m+1) (center m r t) := by
  rw [center_axis]
  have h := (model m r).axis_level (key (.coeff (botLabel m r))) t
  simpa only [model_weight,wt,support_bot,card_empty,Nat.sub_zero] using h

theorem center_commute (m r : ℕ) (t : ℝ) (x : Vec (dim m r)) :
    (model m r).mul (center m r t) x = (model m r).mul x (center m r t) := by
  let G := model m r
  funext i
  have h : G.w i ≤ m+1 := G.degree i
  rw [G.mul_low (center_level _ _ _) (G.level_one _) _ (by omega),
      G.mul_low (G.level_one _) (center_level _ _ _) _ (by omega),add_comm]

#print axioms model
#print axioms pack_mul
#print axioms eval_mul
#print axioms center_commute
end Cyclic.Orders.Nil.Lower
end
