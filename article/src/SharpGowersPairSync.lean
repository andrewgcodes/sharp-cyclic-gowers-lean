import SharpGowersPairGroup

/-! A synchronized pair has a common horizontal coordinate.
Multiplication and lattice descent are exact on these pairs. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)


def Sync (x y : Vec d) := part G 1 x = part G 1 y

def encode (x y : Vec d) : Vec (dim G k) :=
  put G k (part G 1 x) (part G 2 y - part G 2 x) (part G 2 x) (part G 3 y - part G 3 x)

def base (v : Vec (dim G k)) : Vec d :=
  point G (hori G k v) (back G k v) 0
def tip (v : Vec (dim G k)) : Vec d :=
  point G (hori G k v) (back G k v + diff G k v) (high G k v)

lemma sync (v : Vec (dim G k)) : Sync G (base G k v) (tip G k v) := by
  rw [Sync,base,tip,part_one,part_one]

lemma encode_base_tip (v : Vec (dim G k)) : encode G k (base G k v) (tip G k v) = v := by
  simp only [encode,base,tip,part_one,part_two,part_three,add_sub_cancel_left,sub_zero,recover]

lemma base_int {v : Vec (dim G k)} (hv : integral v) : integral (base G k v) := by
  obtain ⟨ha,-,hx,-⟩ := integral_parts G k hv
  exact (point_integral G _ _ _).mpr ⟨ha,hx,integral_zero⟩

lemma tip_int {v : Vec (dim G k)} (hv : integral v) : integral (tip G k v) := by
  obtain ⟨ha,ht,hx,hz⟩ := integral_parts G k hv
  exact (point_integral G _ _ _).mpr ⟨ha,integral_sum hx ht,hz⟩

lemma encode_int {x y : Vec d} (hx : integral x) (hy : integral y) :
    integral (encode G k x y) :=
  put_integral G k (integral_part G 1 hx)
    ((integral_part G 2 hy).sub (integral_part G 2 hx)) (integral_part G 2 hx)
    ((integral_part G 3 hy).sub (integral_part G 3 hx))

lemma sync_mul {x y u v : Vec d} (he : Sync G x y) (hf : Sync G u v) :
    Sync G (G.mul x u) (G.mul y v) := by
  unfold Sync at *
  rw [first_mul,first_mul,he,hf]

lemma encode_mul {x y u v : Vec d} (he : Sync G x y) (hf : Sync G u v) :
    encode G k (G.mul x u) (G.mul y v) =
      (model G k).mul (encode G k x y) (encode G k u v) := by
  have mulparts (a b : Vec d) : G.mul a b =
      point G (part G 1 a + part G 1 b) (part G 2 a + part G 2 b + C G (part G 1 a) (part G 1 b))
        (part G 3 a + part G 3 b + Vertical.F G (part G 1 a) (part G 1 b) -
          D G (part G 1 b) (part G 2 a)) := by
    rw [← mul_point,point_parts,point_parts]
  change _ = op G k _ _
  unfold Sync at *
  simp only [mulparts,encode,op_put,part_one,part_two,part_three,← he,← hf,
    ← Dlinear_apply,map_sub]
  congr 1 <;> abel

lemma encode_equiv {x y u v : Vec d} (he : Sync G x y) (hf : Sync G u v)
    (hx : G.EquivMod x u) (hy : G.EquivMod y v) :
    (model G k).EquivMod (encode G k x y) (encode G k u v) := by
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp hx
  obtain ⟨b,hb,rfl⟩ := Model.equiv_iff.mp hy
  have hab : Sync G a b := by
    unfold Sync at *
    rw [first_mul,first_mul,he] at hf
    exact add_left_cancel hf
  rw [encode_mul G k he hab]
  exact (model G k).equiv_mul (encode_int G k ha hb) _

lemma central {k : ℕ} (hd : degree G k) (a : Vec (count G k)) (x : Vec d) :
    G.mul (lift G k a) x = lift G k a + x ∧ G.mul x (lift G k a) = lift G k a + x := by
  constructor
  · exact funext fun i => G.mul_low (level_lift G k a) (G.level_one _) i (Nat.lt_succ_of_le (hd i))
  · rw [add_comm]
    exact funext fun i => G.mul_low (G.level_one _) (level_lift G k a) i (by have := hd i; omega)

lemma diagonal (hk : k=2 ∨ k=3) (hd : degree G k) {x y : Vec d} (he : Sync G x y) :
    ∃ a : Vec (count G k), x = G.mul (lift G k a) (base G k (encode G k x y)) ∧
      y = G.mul (lift G k a) (tip G k (encode G k x y)) := by
  unfold Sync at he
  refine ⟨part G k x,?_⟩
  rw [(central G hd _ _).1,(central G hd _ _).1]
  rcases hk with rfl|rfl
  · constructor <;> apply part_ext G <;>
      simp only [base,tip,encode,hori_put,diff_put,back_two,map_add,
        part_one,part_two,part_other G 1 _ (by decide : 1 ≠ 2),
        part_lift,he,zero_add,add_zero,
        add_sub_cancel,top_empty G hd]
  · constructor <;> apply part_ext G <;>
      simp only [base,tip,encode,hori_put,diff_put,back_put_three,high_put,map_add,
        part_one,part_two,part_three,part_other G 1 _ (by decide : 1 ≠ 3),
        part_other G 2 _ (by decide : 2 ≠ 3),part_lift,he,zero_add,add_zero,add_sub_cancel]

#print axioms encode_equiv
#print axioms diagonal

end Cyclic.Sharp.Balance.Pair
end
