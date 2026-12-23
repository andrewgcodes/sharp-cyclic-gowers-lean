import OrdersMomentsBase
import ShortLiftCompression

/-! Additive costs for a finite part of a lattice. Scalar stability
charges the repeated copy of a subtree only once. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {b n N D T : ℕ} {V H : Type} [AddCommGroup V] [AddCommGroup H]
  {B : Balls V}

abbrev L (b : ℕ) := Fin b → ℤ
abbrev Pair (H V : Type) := H → H → V

def Box (N : ℕ) (x : L b) := ∀ i, (x i).natAbs ≤ 2^N
def Row (N : ℕ) (x : Fin n → L b) := ∀ i, Box N (x i)

lemma Box.up {x : L b} (hx : Box n x) (h : n ≤ N) : Box N x :=
  fun i => (hx i).trans (Nat.pow_le_pow_right (by decide) h)

lemma box_zero : Box (b := b) N 0 := by simp [Box]

lemma Box.add {x y : L b} (hx : Box N x) (hy : Box N y) : Box (N+1) (x+y) := by
  intro i
  rw [Pi.add_apply,pow_succ]
  have := Int.natAbs_add_le (x i) (y i)
  have := hx i
  have := hy i
  omega

lemma Row.up {x : Fin n → L b} {M : ℕ} (hx : Row N x) (h : N ≤ M) : Row M x :=
  fun i => (hx i).up h

lemma box_cons {x : L b} {xs : Fin n → L b} (hx : Box N x) (hs : Row N xs) :
    Row N (Fin.cons x xs) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i => simpa only [Fin.cons_succ] using hs i

lemma Row.set {x : Fin n → L b} {a : L b} (hx : Row N x) (i : Fin n) (ha : Box N a) :
    Row N (Function.update x i a) := by
  intro j
  by_cases h : j = i
  · simpa only [h,Function.update_self] using ha
  rw [Function.update_of_ne h]
  exact hx j

lemma near_sum {ι : Type} (s : Finset ι) (f : ι → V) (h : ∀ i ∈ s, B.near D (f i)) :
    B.near (s.card * D) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact B.zero _
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,Nat.succ_mul,Nat.add_comm]
    exact B.triangle (h _ (mem_insert_self ..)) (ih (fun i hi => h _ (mem_insert_of_mem hi)))

lemma near_twice [Module ℚ V] (hB : Short.Lift.Stable B) {x : V} (hx : B.near D x) :
    B.near D (x + x) := hB.doubles hx

lemma near_scale [Module ℚ V] (hB : Short.Lift.Stable B) (z : ℤ) {x : V} (hx : B.near D x) :
    B.near D (z • x) := by simpa only [Int.cast_smul_eq_zsmul] using hB z hx

lemma change_near {x y : V} (h : B.near D x) (e : x = y) : B.near D y := e ▸ h

def delta (f : H → V) (x y : H) := f (x+y) - f x - f y

def assoc (C : Pair H V) (x y z : H) := C x y + C (x+y) z - C y z - C x (y+z)

def swap (C : Pair H V) (x y z w : H) :=
  C x y + C z w + C (x+y) (z+w) - C x z - C y w - C (x+z) (y+w)

def Sym (C : Pair H V) := ∀ a b, C a b = C b a

def Assoc (B : Balls V) (D : ℕ) (P : H → Prop) (C : Pair H V) :=
  ∀ a b c, P a → P b → P c → B.near D (assoc C a b c)

lemma delta_sym (f : H → V) : Sym (delta f) := by
  intro a b
  rw [delta,delta,add_comm a b]
  abel

lemma assoc_delta (f : H → V) (a b c : H) : assoc (delta f) a b c = 0 := by
  simp only [assoc,delta,add_assoc]
  abel

lemma assoc_sub (C E : Pair H V) (a b c : H) :
    assoc (C - E) a b c = assoc C a b c - assoc E a b c := by
  simp only [assoc,Pi.sub_apply]
  abel

lemma Assoc.residual {C : Pair H V} {P : H → Prop} (h : Assoc B D P C) (f : H → V) :
    Assoc B D P (delta f - C) := by
  intro a b c ha hb hc
  rw [assoc_sub,assoc_delta,zero_sub]
  exact B.inv (h _ _ _ ha hb hc)

lemma Sym.residual {C : Pair H V} (h : Sym C) (f : H → V) : Sym (delta f - C) := by
  intro a b
  simp only [Pi.sub_apply,delta_sym f a b,h a b]

lemma Assoc.zero {C : Pair H V} {P : H → Prop} (h : Assoc B D P C) (h0 : P 0)
    {a : H} (ha : P a) : B.near D (C 0 0 - C 0 a) := by
  exact change_near (h 0 0 a h0 h0 ha) (by simp only [assoc,zero_add]; abel)

lemma Assoc.swap {C : Pair H V} {P : H → Prop} (h : Assoc B D P C) (hs : Sym C)
    {x y z w : H} (hx : P x) (hy : P y) (hz : P z) (hw : P w)
    (hzw : P (z+w)) (hyw : P (y+w)) :
    B.near (4*D) (Primitive.swap C x y z w) := by
  have e := B.minus (B.minus (h x y (z+w) hx hy hzw) (h y z w hy hz hw))
    (B.minus (h x z (y+w) hx hz hyw) (h z y w hz hy hw))
  rw [show 4*D = D+D+(D+D) by omega]
  refine change_near e ?_
  simp only [assoc,Primitive.swap,hs z y,← add_assoc,add_comm z y]
  abel

#print axioms Assoc.swap
end Cyclic.Orders.Agreement.Primitive
end
