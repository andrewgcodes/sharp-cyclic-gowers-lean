import OrdersNetworkQuantSlots

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def act (x : Vec d) (c : Coeff G) : Coeff G := rho G x *ᵥ c

lemma act_apply (x c a) : act G x c a = ∑ b, rho G x a b * c b := rfl

lemma act_zero_base (c) : act G 0 c = c := by
  have h (a b) : rho G 0 a b = if a=b then 1 else 0 := by
    have e := column G 0 b
    have et : translated G 0 b = mon b.val := by funext z; rw [translated,G.mul_zero]
    rw [et] at e
    exact congrFun (e.unique (delta_col G b)) a
  funext a
  simp [act_apply,h,ite_mul]

lemma act_mul (x y c) : act G (G.mul x y) c = act G x (act G y c) := by
  rw [act,rho_mul,← Matrix.mulVec_mulVec]
  rfl

lemma act_add (x c e) : act G x (c + e) = act G x c + act G x e :=
  Matrix.mulVec_add _ _ _
lemma act_sub (x c e) : act G x (c - e) = act G x c - act G x e :=
  Matrix.mulVec_sub _ _ _
lemma act_zero (x) : act G x 0 = 0 := Matrix.mulVec_zero _

lemma act_level {n x} (hx : G.level n x) (c : Coeff G)
    (a : Index G) (ha : G.step < grade G a + n) : act G x c a = c a := by
  have he (b : Index G) := gap G hx a b (lt_of_le_of_lt b.property ha)
  simp [act_apply,he,ite_mul]

lemma act_top (x c a) (ha : ¬ grade G a < G.step) : act G x c a = c a :=
  act_level G (G.level_one x) c a (by omega)

lemma act_whole {x c} (hx : integral x) (hc : Whole G c) : Whole G (act G x c) := by
  intro a
  choose m hm using rho_integer G hx a
  choose n hn using hc
  exact ⟨∑ b, m b * n b,by simp only [act_apply,hm,hn,Int.cast_sum,Int.cast_mul]⟩

def read (c : Coeff G) (z : Vec d) : ℝ := ∑ a, c a * mon a.val z
lemma read_add (c e z) : read G (c+e) z = read G c z + read G e z := by
  simp [read,add_mul,sum_add_distrib]
lemma read_sub (c e z) : read G (c-e) z = read G c z - read G e z := by
  simp [read,sub_mul,sum_sub_distrib]

lemma read_act (x c z) : read G (act G x c) z = read G c (G.mul z x) := by
  simp only [read,act_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  change _ = c b * translated G x b z
  rw [column G x b z,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma read_whole {c x} (hc : Whole G c) (hx : integral x) :
    ∃ n : ℤ, read G c x = n := by
  choose z hz using hx
  choose p hp using hc
  choose q hq using fun (a : Index G) i => Period.bin_int (a.val i) (z i)
  exact ⟨∑ a, p a * ∏ i, q a i, by
    simp only [read,mon,hz,hp,hq,Int.cast_sum,Int.cast_mul,Int.cast_prod]⟩

def op (x y : Vec (dim G)) :=
  pack G (G.mul (base G x) (base G y)) (coeff G x + act G (base G x) (coeff G y))

@[simp] lemma base_op (x y) : base G (op G x y) = G.mul (base G x) (base G y) :=
  base_pack _ _ _

lemma coeff_op (x y) : coeff G (op G x y) = coeff G x + act G (base G x) (coeff G y) := by
  apply coeff_pack
  intro a ha
  rw [Pi.add_apply,act_top _ _ _ _ ha,small G x a ha,small G y a ha,add_zero]

lemma op_assoc (x y z) : op G (op G x y) z = op G x (op G y z) := by
  apply ext
  · simp only [base_op,G.assoc]
  · simp only [coeff_op,base_op,act_add,act_mul,add_assoc]

@[simp] lemma zero_op (x) : op G 0 x = x := by
  apply ext <;> simp [coeff_op,act_zero_base]
@[simp] lemma op_zero (x) : op G x 0 = x := by
  apply ext <;> simp [coeff_op,act_zero]

lemma op_integral {x y} (hx : integral x) (hy : integral y) : integral (op G x y) := by
  refine pack_integral G (G.mul_integral (base_integral G hx) (base_integral G hy)) ?_
  intro a
  obtain ⟨m,hm⟩ := coeff_whole G hx a
  obtain ⟨n,hn⟩ := act_whole G (base_integral G hx) (coeff_whole G hy) a
  exact ⟨m+n,by rw [Int.cast_add,Pi.add_apply,hm,hn]⟩

#print axioms op_assoc
#print axioms read_act

end Cyclic.Orders.Nil.Quant
end
