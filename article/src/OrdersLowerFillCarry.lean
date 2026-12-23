import OrdersLowerFillBase

/-! Error propagation through binary carries. The diagonal has zero
error and a carry of one digit costs at most a fixed multiple of D.
Thus a successor costs O(N) and a general sum O(N²) at bit length N. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open scoped Classical
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] {B : Balls V} {E : Pair ℤ V} {D T : ℕ} {M : ℤ}

def InRange (M z : ℤ) : Prop := -M ≤ z ∧ z ≤ M

structure Binary (B : Balls V) (D : ℕ) (M : ℤ) (E : Pair ℤ V) : Prop where
  pos : 1 ≤ M
  sym : Sym E
  assoc : Assoc B D (InRange (4*M)) E
  zero : ∀ x, InRange (4*M) x → B.near D (E x 0)
  diag : ∀ x, 0 ≤ x → E x x = 0
  even : ∀ x, 0 ≤ x → B.near D (E (x+x) 1)
  inverse : ∀ x, E x (-x) = 0

namespace Binary
variable (h : Binary B D M E)
include h

lemma rearrange {x y z w : ℤ} (hx : InRange (4*M) x) (hy : InRange (4*M) y)
    (hz : InRange (4*M) z) (hw : InRange (4*M) w)
    (hzw : InRange (4*M) (z+w)) (hyw : InRange (4*M) (y+w)) :
    B.near (4*D) (swap E x y z w) := h.assoc.swap h.sym hx hy hz hw hzw hyw

lemma bit {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    B.near D (E x y) := by
  have := h.pos
  rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl
  · exact h.zero _ (by unfold InRange; omega)
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
  · rw [h.sym]
    exact h.zero _ (by unfold InRange; omega)
  rw [h.diag _ (by omega)]
  exact B.zero _

variable [Module ℚ V] (hB : Short.Lift.Stable B)
include hB

lemma twice {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 2*M) (hy : 0 ≤ y) (hy' : y ≤ 2*M)
    (he : B.near T (E x y)) :
    B.near (4*D+T) (E (x+x) (y+y)) := by
  have hf := h.rearrange (x := x) (y := x) (z := y) (w := y)
    (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
    (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
  refine change_near (B.triangle hf (near_twice hB he)) ?_
  rw [swap,h.diag _ hx,h.diag _ hy,h.diag _ (add_nonneg hx hy)]
  abel

lemma successor (N : ℕ) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 2^N) (hm : x ≤ M) :
    B.near ((6*N+1)*D) (E x 1) := by
  induction N generalizing x with
  | zero =>
    simpa only [mul_zero,zero_add,one_mul] using h.bit hx (by simpa using hx')
      (show (0:ℤ) ≤ 1 by omega) le_rfl
  | succ n ih =>
    rw [pow_succ] at hx'
    let a := x/2
    have ha : 0 ≤ a := by unfold a; omega
    have ham : a ≤ M := by unfold a; omega
    have := h.pos
    have he := h.even _ ha
    rcases (show x = a+a ∨ x = a+a+1 by unfold a; omega) with hx₀|hx₁
    · rw [hx₀]
      exact B.mono (Nat.le_mul_of_pos_left _ (by omega)) he
    have h2 := h.twice hB ha (by omega) (show (0:ℤ) ≤ 1 by omega) (by omega)
      (ih ha (by omega) ham)
    have hc := h.assoc (a+a) 1 1 (by unfold InRange; omega)
      (by unfold InRange; omega) (by unfold InRange; omega)
    refine B.mono ?_ (change_near (B.triangle hc (B.minus h2 he)) ?_)
    · nlinarith
    rw [Primitive.assoc,h.diag 1 (by omega),hx₁]
    abel

lemma carry (N : ℕ) {x t : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 2^N) (hm : x ≤ M)
    (ht : 0 ≤ t) (ht' : t ≤ 2) :
    B.near ((6*N+5)*D) (E (x+x) t) := by
  have := h.pos
  rcases (show t = 0 ∨ t = 1 ∨ t = 1+1 by omega) with rfl|rfl|rfl
  · exact B.mono (Nat.le_mul_of_pos_left _ (by omega)) (h.zero _ (by unfold InRange; omega))
  · exact B.mono (Nat.le_mul_of_pos_left _ (by omega)) (h.even _ hx)
  refine B.mono ?_ (h.twice hB hx (by omega) (show (0:ℤ) ≤ 1 by omega) (by omega)
    (h.successor hB N hx hx' hm))
  nlinarith

lemma positive (N : ℕ) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2^N)
    (hy' : y ≤ 2^N) (hm : x ≤ M) (hm' : y ≤ M) :
    B.near ((30*(N+1)^2)*D) (E x y) := by
  induction N generalizing x y with
  | zero =>
    exact B.mono (Nat.le_mul_of_pos_left _ (by decide)) (h.bit hx (by simpa using hx')
      hy (by simpa using hy'))
  | succ n ih =>
    rw [pow_succ] at hx' hy'
    let a := x / 2
    let b := y / 2
    let i := x % 2
    let j := y % 2
    have ha : 0 ≤ a := by unfold a; omega
    have hb : 0 ≤ b := by unfold b; omega
    have hi : 0 ≤ i ∧ i ≤ 1 := by unfold i; omega
    have hj : 0 ≤ j ∧ j ≤ 1 := by unfold j; omega
    have hxi : x = a+a+i := by unfold a i; omega
    have hyj : y = b+b+j := by unfold b j; omega
    have := h.pos
    have hd := h.twice hB ha (by omega) hb (by omega) (ih ha hb (by omega)
      (by omega) (by omega) (by omega))
    have hij := h.bit hi.1 hi.2 hj.1 hj.2
    have hs := h.carry hB (n+1) (x := a+b) (t := i+j)
      (by omega) (by rw [pow_succ]; omega) (by omega) (by omega) (by omega)
    have H (z t : ℤ) (hz : 0 ≤ z) (hmz : z ≤ M) (ht : 0 ≤ t ∧ t ≤ 1) :
        B.near D (E (z+z) t) := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
      · exact h.zero _ (by unfold InRange; omega)
      exact h.even _ hz
    have hx₁ := H a i ha (by omega) hi
    have hy₁ := H b j hb (by omega) hj
    have he := h.rearrange (x := a+a) (y := b+b) (z := i) (w := j)
      (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
      (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
    refine B.mono ?_ (change_near (B.minus (B.minus (B.triangle (B.triangle hd hij) hs)
      (B.triangle hx₁ hy₁)) he) ?_)
    · nlinarith
    rw [swap,hxi,hyj,show a+b+(a+b) = a+a+(b+b) by omega]
    abel

end Binary
#print axioms Binary.positive
end Cyclic.Orders.Agreement.Primitive
end
