import OrdersGowersLowerDefs
import OrdersBalanceProduct

/-!
Realize both cycles using a single interleaved product. Its step is
the maximum of the two given steps, so the competitor step need not
coincide with the order of the target obstruction.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Joining
open Balance Sharp.Vertical MeasureTheory
open Sharp (Z)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d e a p m r : ℕ} {G : Model d} {K : Model a} {J : Model e}


def dims (d e : ℕ) : Bool → ℕ
  | false => d
  | true => e

def factors (G : Model d) (J : Model e) : ∀ i : Bool, Model (dims d e i)
  | false => G
  | true => J

def joint (G : Model d) (J : Model e) := Interleaved.model (factors G J)

def splitCycles (g : Cycle G p) (j : Cycle J p) :
    ∀ i : Bool, Cycle (factors G J i) p
  | false => g
  | true => j

def combine (g : Cycle G p) (j : Cycle J p) : Cycle (joint G J) p where
  path n := Interleaved.pack (factors G J) (fun i => (splitCycles g j i).path n)
  curve := by
    unfold Model.Curve
    refine Interleaved.all_keys (factors G J) ?_
    intro i l
    simpa only [joint,Interleaved.model,Interleaved.weight_key,Interleaved.pack_key]
      using (splitCycles g j i).curve l
  zero := by
    apply Interleaved.ext_read (factors G J)
    intro i
    rw [Interleaved.read_pack,Cycle.zero]
    rfl
  periodic x y he :=
    Interleaved.equiv_pack (factors G J) fun i => (splitCycles g j i).periodic x y he

def component (G : Model d) (J : Model e) (i : Bool) :
    (joint G J).Hom (factors G J i) := Interleaved.projection (factors G J) i

lemma component_continuous (G : Model d) (J : Model e) (i : Bool) :
    Continuous (component G J i).toFun := continuous_pi fun _ => continuous_apply _

lemma component_eq (g : Cycle G p) (j : Cycle J p) (i : Bool) (n : ℤ) :
    (component G J i).toFun ((combine g j).path n) = (splitCycles g j i).path n :=
  Interleaved.read_pack (factors G J) (fun i => (splitCycles g j i).path n) i

variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}
variable {F : (model m r).Readout} {B : J.Readout} {ε : ℝ}

theorem from_product (h : uniform u F B ε (joint (model m r) J)) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ j : Cycle J p,
      ‖𝔼 x, F ((model m r).project ((u p).rep x)) * conj (B (J.project (j.rep x)))‖ ≤ ε := by
  obtain ⟨P,hP⟩ := h (component (model m r) J false) (component (model m r) J true)
    (component_continuous _ _ false) (component_continuous _ _ true)
  refine ⟨P,?_⟩
  intro p _ hp ht j
  have he : Represents (component (model m r) J false) (combine (u p) j) (u p) := by
    intro n
    rw [component_eq]
    exact .refl _
  have hi (x : ZMod p) :
      (component (model m r) J true).toFun ((combine (u p) j).rep x) = j.rep x :=
    component_eq (u p) j true _
  have hh := hP p hp ht _ he
  simpa only [hi] using hh

#print axioms combine
#print axioms from_product

end Cyclic.Orders.Nil.Lower.Joining
end
