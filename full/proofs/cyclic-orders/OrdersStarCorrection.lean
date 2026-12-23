import OrdersStarFibre

/-! Correct a rectangle by two differences of historical words.
The coefficient bound for each corrected word is independent of
the dilation and all three measured pairs are preserved. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


variable {J V : Type} [Fintype J] [AddCommGroup V] {p k b : ℕ} [Fact (Nat.Prime p)]

def rect (w : J → ℤ) (a a₀ : ZMod p) :=
  grid w (fun _ => step a a₀)

structure Correction (S : J → ZMod p → Prop) (w : J → ℤ) (a a₀ : ZMod p)
    (k : ℕ) (T : ZMod p → Prop) (D : ℕ) where
  u : ∀ t : ZMod p, ∀ j, Walk (S j) k t
  i : ZMod p
  j : ZMod p
  l : ZMod p
  m : ZMod p
  hi : T i
  hj : T j
  hl : T l
  hm : T m
  eq : a-a₀ = (i-j) + D*(l-m)

namespace Correction
variable {S : J → ZMod p → Prop} {w : J → ℤ} {a a₀ : ZMod p} {T : ZMod p → Prop}
  {D : ℕ} (C : Correction S w a a₀ k T D)

def first := rect w a a₀ - (moves C.u w C.i - moves C.u w C.j)
def second := moves C.u w C.m - moves C.u w C.l

def result (q : J → ZMod p → V) :=
  eval (Function.uncurry q) C.first + D • eval (Function.uncurry q) C.second

omit [Fintype J] in
lemma support (ha : ∀ j, w j ≠ 0 → S j a ∧ S j a₀) :
    Supported (Function.uncurry S) C.first ∧ Supported (Function.uncurry S) C.second := by
  have h (t) : Supported (Function.uncurry S) (moves C.u w t) :=
    grid_domain (A:=Function.uncurry S) fun j _ => (C.u t j).domain
  have hr : Supported (Function.uncurry S) (rect w a a₀) :=
    grid_domain (A:=Function.uncurry S) fun j hj => step_domain (ha j hj).1 (ha j hj).2
  exact ⟨hr.sub ((h _).sub (h _)),(h _).sub (h _)⟩

lemma bounds (h : cost w ≤ 2^b) :
    cost C.first ≤ 2^(b+k+2) ∧ cost C.second ≤ 2^(b+k+2) := by
  have hh (t) : cost (moves C.u w t) ≤ 2^(b+k) :=
    grid_cost _ _ h (fun j => (C.u t j).bound)
  have hb (s t) : cost (moves C.u w s - moves C.u w t) ≤ 2^(b+k) * 2 :=
    (cost_sub _ _).trans (by rw [mul_two];exact Nat.add_le_add (hh _) (hh _))
  have hr : cost (rect w a a₀) ≤ 2^(b+1) :=
    grid_cost _ _ h (fun _ => by simpa using step_cost a a₀)
  rw [pow_add (2:ℕ) (b+k) 2]
  have hle : 2^(b+1) ≤ 2^(b+k)*2 := by
    rw [← pow_succ];exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨(cost_sub _ _).trans (by have := hb C.i C.j; omega),
    (hb _ _).trans (by omega)⟩

theorem preserves (q : J → ZMod p → V)
    (h : ∀ t v, T t → T v → Matches C.u w q t v) :
    C.result q = eval (fun j => q j a - q j a₀) w := by
  have h₁ := h _ _ C.hi C.hj
  have h₂ := h _ _ C.hm C.hl
  unfold Matches at h₁ h₂
  rw [result,first,second,eval_diff,eval_diff,eval_diff,h₁,h₂,sub_self,sub_self,
    sub_zero,smul_zero,add_zero,rect,eval_grid]
  exact eval_eq _ (fun j _ => eval_step (q j) _ _)

#print axioms support
#print axioms bounds
#print axioms preserves
end Correction
end Cyclic.Orders.Joint.Menu
end
