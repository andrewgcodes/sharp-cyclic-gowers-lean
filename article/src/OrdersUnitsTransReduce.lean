import OrdersUnitsTransSlots

/-! An arbitrary coefficient vector can be changed by a translated
integer-valued polynomial to have lower coefficients in [0,1), without
changing a top coefficient. The prescribed top change is made first. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil Nil.Bin Finset
open Nil.Quant (Coeff Whole act)
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} {G : Model d}

def term (Q : Index G) (t : ℝ) : Coeff G := fun i => if i = Q then t else 0

lemma read_term (Q : Index G) (t : ℝ) (x : Vec d) :
    Quant.read G (term Q t) x = t * mon Q.val x := by
  simp [Quant.read,term,ite_mul]

lemma change_whole (Q : Index G) {s t : ℝ} {g : Vec d}
    (h : ∀ z, integral z → ∃ j : ℤ, (t-s) * mon Q.val (G.mul z (G.inv g)) = j) :
    Whole G (act G (G.inv g) (term Q t - term Q s)) := by
  have hr : Represents G (fun z => (t-s) * mon Q.val (G.mul z (G.inv g)))
      (act G (G.inv g) (term Q t - term Q s)) := by
    intro z
    change _ = Quant.read G _ _
    rw [Quant.read_act,Quant.read_sub,read_term,read_term,← sub_mul]
  exact hr.integral h

lemma whole_add {v w : Coeff G} (hv : Whole G v) (hw : Whole G w) : Whole G (v+w) := by
  intro i
  obtain ⟨a,ha⟩ := hv i
  obtain ⟨b,hb⟩ := hw i
  exact ⟨a+b,by rw [Int.cast_add,Pi.add_apply,ha,hb]⟩

lemma act_trivial {j : ℕ} {w : Coeff G} (hw : ∀ b, j < grade G b → w b = 0)
    (x : Vec d) (a : Index G) (ha : j ≤ grade G a) : act G x w a = w a := by
  rw [Quant.act_apply,sum_eq_single a]
  · rw [gap G (G.level_one x) a a (by omega),if_pos rfl,one_mul]
  · intro b _ he
    by_cases hb : j < grade G b
    · rw [hw b hb,mul_zero]
    rw [gap G (G.level_one x) a b (by omega),if_neg (Ne.symm he),zero_mul]
  · simp

lemma reduce_coeff (x : Vec d) (u : Coeff G) (j : ℕ) :
    ∃ w, Whole G w ∧
      (∀ i, j ≤ grade G i → (u + act G x w) i = u i) ∧
      ∀ i, grade G i < j → |(u + act G x w) i| ≤ 1 := by
  induction j generalizing u with
  | zero =>
    exact ⟨0,fun _ => ⟨0,by simp⟩,fun i _ => by rw [Quant.act_zero,add_zero],
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    let c : Coeff G := fun i => if grade G i = j then -(⌊u i⌋:ℝ) else 0
    have hi : Whole G c := by
      intro i
      by_cases h : grade G i = j
      · exact ⟨-⌊u i⌋,by simp [c,h]⟩
      exact ⟨0,by simp [c,h]⟩
    have hact := act_trivial (j := j) (w := c) (fun i h => if_neg h.ne') x
    obtain ⟨w,hw,ht,hl⟩ := ih (u + act G x c)
    refine ⟨c+w,whole_add hi hw,?_,?_⟩
    · intro i h
      rw [Quant.act_add,← add_assoc,ht i (by omega),Pi.add_apply,hact i (by omega),
        show c i = 0 from if_neg (by omega),add_zero]
    intro i h
    rw [Quant.act_add,← add_assoc]
    by_cases he : grade G i < j
    · exact hl i he
    have hi' : grade G i = j := by omega
    rw [ht i hi'.ge,Pi.add_apply,hact i hi'.ge,show c i = _ from if_pos hi',← sub_eq_add_neg]
    exact (abs_of_nonneg (Int.fract_nonneg (u i))).le.trans (Int.fract_lt_one _).le

lemma prescribe (Q : Index G) (x : Vec d) {s t B : ℝ}
    (h : ∃ z : ℤ, s - t = z) (hB : 1 ≤ B) (ht : |t| ≤ B) :
    ∃ w, Whole G w ∧ (∀ i, |(term Q s + act G x w) i| ≤ B) ∧
      ∀ i, grade G i = G.step → (term Q s + act G x w) i = term Q t i := by
  let a := term Q t - term Q s
  have hi : Whole G a := by
    obtain ⟨z,hz⟩ := h
    intro i
    by_cases he : i = Q
    · exact ⟨-z,by simp [a,term,he,← hz]⟩
    exact ⟨0,by simp [a,term,he]⟩
  obtain ⟨w,hw,hh,hl⟩ := reduce_coeff x (term Q s + act G x a) G.step
  have he (i : Index G) (h : G.step ≤ grade G i) :
      (term Q s + act G x (a+w)) i = term Q t i := by
    rw [Quant.act_add,← add_assoc,hh i h,Pi.add_apply,Quant.act_top G x a i (not_lt.mpr h)]
    exact add_sub_cancel (term Q s i) (term Q t i)
  refine ⟨a+w,whole_add hi hw,?_,fun i h => he i h.ge⟩
  intro i
  rcases lt_or_ge (grade G i) G.step with h|h
  · rw [Quant.act_add,← add_assoc]
    exact (hl i h).trans hB
  rw [he i h,term]
  split
  · exact ht
  exact (abs_zero.le.trans zero_le_one).trans hB

#print axioms change_whole
#print axioms prescribe
end Cyclic.Orders.Agreement.Trans
end
