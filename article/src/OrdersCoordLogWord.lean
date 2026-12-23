import OrdersQuotDefs
import SharpControlWords

/-! Rational weighted polynomial substitution for the exponential
coordinates of an arbitrary ordered group. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset
open Cyclic.Sharp.Balance (Word)
set_option autoImplicit false
variable {d e k : ℕ} (G : Model d) {v : Fin e → ℕ}

def WMap (v : Fin e → ℕ) (p : Vec e → Vec e → Vec d) : Prop :=
  ∀ i, Word v (G.w i) (fun x y => p x y i)

namespace WMap
variable {G} {p q : Vec e → Vec e → Vec d}

lemma zero : G.WMap v (fun _ _ => 0) := fun _ => Word.zero
lemma fst : G.WMap G.w (fun x _ => x) := Word.fst
lemma snd : G.WMap G.w (fun _ y => y) := Word.snd

lemma add (hp : G.WMap v p) (hq : G.WMap v q) : G.WMap v (fun x y => p x y + q x y) :=
  fun i => (hp i).add (hq i)

lemma sub (hp : G.WMap v p) (hq : G.WMap v q) : G.WMap v (fun x y => p x y - q x y) :=
  fun i => (hp i).sub (hq i)

lemma cross {f} (hf : Cross G.w k f) (hp : G.WMap v p) (hq : G.WMap v q) :
    Word v k (fun x y => f (p x y) (q x y)) := by
  induction hf with
  | zero => exact Word.zero
  | pair i j => exact (hp i).mul (hq j)
  | left i _ ih => exact (hp i).mul ih
  | right i _ ih => exact (hq i).mul ih
  | scale a _ ih => exact ih.scale a
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

lemma prod (hp : G.WMap v p) (hq : G.WMap v q) :
    G.WMap v (fun x y => G.mul (p x y) (q x y)) := by
  intro i
  simpa only [sub_add_cancel] using (cross (G.law i) hp hq).add ((hp i).add (hq i))

lemma pow (hp : G.WMap v p) (n : ℕ) : G.WMap v (fun x y => G.pow (p x y) n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.prod hp

end WMap

variable {p : Vec e → Vec e → Vec d}

theorem log_word (hp : G.WMap v p) : G.WMap v (fun x y => G.log (p x y)) := by
  intro i
  simp only [log,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Word.sum (F := fun n x y => G.logWeight n * G.pow (p x y) n i)
  intro n _
  obtain ⟨r,hr⟩ := G.logWeight_rat n
  simp only [hr]
  exact (hp.pow n i).scale r

theorem exp_word (hp : G.WMap v p) : G.WMap v (fun x y => G.exp (p x y)) := by
  suffices ∀ n, G.WMap v (fun x y => G.liftLog (p x y) n) from this (G.step+1)
  intro n
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.add (hp.sub (G.log_word ih))

theorem logMul_word : G.WMap G.w G.logMul :=
  G.log_word ((G.exp_word .fst).prod (G.exp_word .snd))

@[simp] lemma logMul_zero (x : Vec d) : G.logMul x 0 = x := by simp [logMul]
@[simp] lemma zero_logMul (x : Vec d) : G.logMul 0 x = x := by simp [logMul]

theorem logMul_law (i : Fin d) :
    Cross G.w (G.w i) (fun x y => G.logMul x y i - (x i + y i)) := by
  simpa only [logMul_zero,zero_logMul,Pi.zero_apply,add_zero] using (G.logMul_word i).mixed

#print axioms log_word
#print axioms exp_word
#print axioms logMul_law
end Cyclic.Orders.Nil.Model
