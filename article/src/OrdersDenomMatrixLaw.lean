import OrdersDenomMatrixDefs
import OrdersShortRawDefs

/-! Enumerate entries by increasing weight gap. Matrix multiplication
expressed on these entries obeys the required weighted cross law. -/

noncomputable section
namespace Cyclic.Orders.Nil.Tri
open Finset
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι]

variable (w : ι → ℕ)

def gap (p : Edge w) := w p.val.2 - w p.val.1

def order : Fin (dim w) ≃ Edge w :=
  let e := (Fintype.equivFin (Edge w)).symm
  (Tuple.sort (fun j => gap w (e j))).trans e

def key (a b : ι) (h : w a < w b) : Fin (dim w) := (order w).symm ⟨(a,b),h⟩
def weight (i : Fin (dim w)) := gap w (order w i)

theorem monotone : Monotone (weight w) :=
  Tuple.monotone_sort (fun j => gap w ((Fintype.equivFin (Edge w)).symm j))

theorem weight_key {a b : ι} (h : w a < w b) :
    weight w (key w a b h) = w b - w a := by simp [weight,key,gap]

theorem keys {P : Fin (dim w) → Prop}
    (h : ∀ a b (hab : w a < w b), P (key w a b hab)) (i) : P i := by
  simpa only [key,Prod.mk.eta,Subtype.coe_eta,Equiv.symm_apply_apply] using
    h (order w i).val.1 (order w i).val.2 (order w i).property

def pack (A : Matrix ι ι ℝ) : Vec (dim w) :=
  fun i => A (order w i).val.1 (order w i).val.2

def strict (x : Vec (dim w)) : Matrix ι ι ℝ :=
  Matrix.of fun a b => if h : w a < w b then x (key w a b h) else 0

lemma pack_key (A : Matrix ι ι ℝ) {a b : ι} (h : w a < w b) :
    pack w A (key w a b h) = A a b := by simp [pack,key]

lemma strict_key (x : Vec (dim w)) {a b : ι} (h : w a < w b) :
    strict w x a b = x (key w a b h) := dif_pos h

lemma strict_off (x : Vec (dim w)) {a b : ι} (h : ¬ w a < w b) :
    strict w x a b = 0 := dif_neg h

variable [DecidableEq ι]

def read (x : Vec (dim w)) := (1 : Matrix ι ι ℝ) + strict w x

lemma read_key (x : Vec (dim w)) {a b : ι} (h : w a < w b) :
    read w x a b = x (key w a b h) := by
  rw [read,Matrix.add_apply,Matrix.one_apply,if_neg (ne_of_apply_ne w h.ne),
    strict_key w x h,zero_add]

lemma read_off (x : Vec (dim w)) {a b : ι} (h : ¬ w a < w b) :
    read w x a b = if a = b then 1 else 0 := by
  rw [read,Matrix.add_apply,Matrix.one_apply,strict_off w x h,add_zero]

theorem read_pack {A : Matrix ι ι ℝ}
    (h : ∀ a b, ¬w a < w b → A a b = if a = b then 1 else 0) :
    read w (pack w A) = A := by
  ext a b
  by_cases e : w a < w b
  · rw [read_key w _ e,pack_key w _ e]
  · rw [read_off w _ e,h a b e]

@[simp] theorem pack_read (x : Vec (dim w)) : pack w (read w x) = x := by
  funext i; revert i
  refine keys w ?_
  intro a b h
  rw [pack_key w _ h,read_key w x h]

theorem read_injective : Function.Injective (read w) :=
  Function.LeftInverse.injective (pack_read w)

theorem product (x y : Vec (dim w)) :
    read w x * read w y = 1 + strict w x + strict w y + strict w x * strict w y := by
  rw [read,read,mul_add,mul_one,add_mul,one_mul,← add_assoc]

def join (x y : Vec (dim w)) := pack w (read w x * read w y)

theorem read_join (x y : Vec (dim w)) :
    read w (join w x y) = read w x * read w y := by
  apply read_pack w
  intro a b h
  rw [product,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,strict_off w x h,
    strict_off w y h,add_zero,add_zero,Matrix.one_apply,Matrix.mul_apply]
  suffices (∑ c, strict w x a c * strict w y c b) = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro c _
  by_cases ha : w a < w c
  · rw [strict_off w y (show ¬ w c < w b by omega),mul_zero]
  · rw [strict_off w x ha,zero_mul]

theorem join_assoc (x y z : Vec (dim w)) :
    join w (join w x y) z = join w x (join w y z) := by
  apply read_injective w
  rw [read_join,read_join,read_join,read_join,mul_assoc]

lemma join_correction (x y : Vec (dim w)) {a b : ι} (h : w a < w b) :
    join w x y (key w a b h) - (x (key w a b h) + y (key w a b h)) =
      ∑ c, strict w x a c * strict w y c b := by
  rw [join,pack_key w _ h,product,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
    Matrix.one_apply,if_neg (ne_of_apply_ne w h.ne),zero_add,strict_key w x h,
    strict_key w y h,Matrix.mul_apply,add_sub_cancel_left]

theorem join_law (i : Fin (dim w)) :
    Cross (weight w) (weight w i) (fun x y => join w x y i - (x i + y i)) := by
  revert i
  refine keys w ?_
  intro a b h
  simp_rw [join_correction w _ _ h]
  refine Cyclic.Coord.Cross.sum fun c => ?_
  by_cases hac : w a < w c
  · by_cases hcb : w c < w b
    · simp_rw [strict_key w _ hac,strict_key w _ hcb]
      exact (Cyclic.Coord.Cross.pair _ _).mono (by
        rw [weight_key,weight_key,weight_key]; omega)
    · simp only [strict_off w _ hcb,mul_zero]
      exact .zero
  · simp only [strict_off w _ hac,zero_mul]
    exact .zero

lemma entry_integral {x : Vec (dim w)} (hx : integral x) (a b : ι) :
    ∃ z : ℤ, read w x a b = (z:ℝ) := by
  by_cases h : w a < w b
  · rw [read_key w x h]
    exact hx _
  rw [read_off w x h]
  exact ⟨if a = b then 1 else 0,by simp⟩

theorem join_integral {x y : Vec (dim w)} (hx : integral x) (hy : integral y) :
    integral (join w x y) := by
  intro i; revert i
  refine keys w ?_
  intro a b h
  rw [join,pack_key w _ h,Matrix.mul_apply]
  choose u hu using fun c => entry_integral w hx a c
  choose v hv using fun c => entry_integral w hy c b
  exact ⟨∑ c, u c * v c,by simp only [Int.cast_sum,Int.cast_mul,hu,hv]⟩

#print axioms read_join
#print axioms join_law
#print axioms join_integral
end Cyclic.Orders.Nil.Tri
end
