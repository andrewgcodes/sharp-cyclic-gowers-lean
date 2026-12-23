import DescentSharpGrid
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.ZMod.Basic

/-! A Freiman embedding of the digit grid in a cyclic group. Each digit
is less than half the radix. A sum of two encodings therefore has no carry
and stays below the period. -/
noncomputable section
namespace Cyclic.DescentSharp
open Counting Finset
open scoped Classical
set_option autoImplicit false

variable {n b p m : ℕ}

def write (r : ℕ) (f : Fin m → ℕ) := Nat.ofDigits r (List.ofFn f)

lemma write_add (r : ℕ) (f g : Fin m → ℕ) :
    write r f + write r g = write r (fun i => f i + g i) := by
  unfold write
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ,Nat.ofDigits_cons]
    rw [← ih (fun i => f i.succ) (fun i => g i.succ)]
    ring

lemma write_lt {r : ℕ} (hr : 1 < r) {f : Fin m → ℕ} (hf : ∀ i, f i < r) :
    write r f < r^m := by
  have h : ∀ a ∈ List.ofFn f, a < r := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hf i
  simpa [write] using Nat.ofDigits_lt_base_pow_length hr h

lemma write_inj {r : ℕ} (hr : 1 < r) {f g : Fin m → ℕ}
    (hf : ∀ i, f i < r) (hg : ∀ i, g i < r) (he : write r f = write r g) : f = g := by
  apply List.ofFn_injective
  apply Nat.ofDigits_inj_of_len_eq hr (by simp) _ _ he
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hf i
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hg i

def digits (x : Grid n b) (i : Fin (n+n)) : ℕ := (Fin.append x.1 x.2 i).val

def encode (p : ℕ) (x : Grid n b) : ZMod p := write (2*b) (digits x)
def limit (n b : ℕ) := (2*b)^(n+n)

lemma digits_lt (x y : Grid n b) (i : Fin (n+n)) : digits x i + digits y i < 2*b := by
  rw [two_mul]
  exact Nat.add_lt_add (Fin.isLt _) (Fin.isLt _)

variable [NeZero b]

lemma encoded_sum (hp : limit n b < p) (x y : Grid n b) :
    (encode p x + encode p y).val = write (2*b) (fun i => digits x i + digits y i) := by
  have h : 1 < 2*b := by have := NeZero.pos b; omega
  rw [encode,encode,← Nat.cast_add,write_add]
  exact ZMod.val_natCast_of_lt ((write_lt h (digits_lt x y)).trans hp)

lemma freiman (hp : limit n b < p) {x y z w : Grid n b}
    (he : encode p x + encode p y = encode p z + encode p w) (i : Fin (n+n)) :
    digits x i + digits y i = digits z i + digits w i := by
  have h : 1 < 2*b := by have := NeZero.pos b; omega
  have e := congrArg ZMod.val he
  rw [encoded_sum hp,encoded_sum hp] at e
  exact congrFun (write_inj h (digits_lt x y) (digits_lt z w) e) i

theorem encode_injective (hp : limit n b < p) :
    Function.Injective (encode p : Grid n b → ZMod p) := by
  intro x y h
  have e (i : Fin (n+n)) : digits x i = digits y i :=
    Nat.add_right_cancel (freiman hp (x := x) (y := x) (z := y) (w := x)
      (congrArg (· + encode p x) h) i)
  apply Prod.ext
  · funext i
    exact Fin.ext (by simpa only [digits,Fin.append_left] using e (Fin.castAdd n i))
  · funext i
    exact Fin.ext (by simpa only [digits,Fin.append_right] using e (Fin.natAdd n i))

def domain (n b p : ℕ) := Set.range (encode p : Grid n b → ZMod p)

def decode (n b : ℕ) [NeZero b] (x : ZMod p) : Grid n b :=
  Function.invFun (encode p : Grid n b → ZMod p) x

omit [NeZero b] in
lemma domain_mem (p : ℕ) (x : Grid n b) : encode p x ∈ domain n b p := ⟨x,rfl⟩

lemma decode_encode (hp : limit n b < p) (x : Grid n b) : decode n b (encode p x) = x :=
  Function.leftInverse_invFun (encode_injective hp) x

lemma encode_decode (hp : limit n b < p) {x : ZMod p} (hx : x ∈ domain n b p) :
    encode p (decode n b x) = x := by
  obtain ⟨x,rfl⟩ := hx
  rw [decode_encode hp]

def coord (n b : ℕ) [NeZero b] (i : Fin (n+n)) (x : ZMod p) : ℤ := digits (decode n b x) i

theorem coord_sum (hp : limit n b < p) (i : Fin (n+n)) {x y z w : ZMod p}
    (hx : x ∈ domain n b p) (hy : y ∈ domain n b p)
    (hz : z ∈ domain n b p) (hw : w ∈ domain n b p) (he : x+y=z+w) :
    coord n b i x + coord n b i y = coord n b i z + coord n b i w := by
  have hh : encode p (decode n b x) + encode p (decode n b y) =
      encode p (decode n b z) + encode p (decode n b w) := by
    rwa [encode_decode hp hx,encode_decode hp hy,encode_decode hp hz,encode_decode hp hw]
  unfold coord
  exact_mod_cast freiman hp hh i

#print axioms encode_injective
#print axioms coord_sum

end Cyclic.DescentSharp
