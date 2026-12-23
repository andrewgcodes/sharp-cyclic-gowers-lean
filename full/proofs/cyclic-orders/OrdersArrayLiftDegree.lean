import OrdersArrayLiftIndexCount
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! Use ordinary polynomial coordinates in the sample
variables. A bound of k permits degrees through k minus one.
This leaves one positive weight for the live argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial


abbrev Sample (m : ℕ) := Fin m → ℝ

def Bounded (k : ℕ) (f : Sample m → ℝ) :=
  ∃ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ k-1 ∧ ∀ z, eval z P = f z

variable {f g : Sample m → ℝ}

lemma constant (c : ℝ) (k : ℕ) : Bounded (m:=m) k (fun _ => c) :=
  ⟨C c,by simp,fun z => by rw [eval_C]⟩

lemma Bounded.mono (hf : Bounded k f) (h : k ≤ j) : Bounded j f := by
  obtain ⟨P,hp,he⟩ := hf
  exact ⟨P,hp.trans (Nat.sub_le_sub_right h _),he⟩

lemma Bounded.add (hf : Bounded k f) (hg : Bounded k g) :
    Bounded k (fun z => f z + g z) := by
  obtain ⟨P,hp,he⟩ := hf
  obtain ⟨Q,hq,he'⟩ := hg
  exact ⟨P+Q,(totalDegree_add _ _).trans (max_le hp hq),
    fun z => by rw [map_add,he,he']⟩

lemma Bounded.mul (hf : Bounded k f) (hg : Bounded j g) :
    Bounded (k+j) (fun z => f z * g z) := by
  obtain ⟨P,hp,he⟩ := hf
  obtain ⟨Q,hq,he'⟩ := hg
  exact ⟨P*Q,(totalDegree_mul _ _).trans (by omega),
    fun z => by rw [map_mul,he,he']⟩

lemma Bounded.scale (c : ℝ) (hf : Bounded k f) :
    Bounded k (fun z => c * f z) := by
  simpa only [zero_add] using (constant c 0).mul hf

#print axioms constant
#print axioms Bounded.mono
#print axioms Bounded.add
#print axioms Bounded.mul
#print axioms Bounded.scale

end Cyclic.Orders.Joint.ArrayLift
end
