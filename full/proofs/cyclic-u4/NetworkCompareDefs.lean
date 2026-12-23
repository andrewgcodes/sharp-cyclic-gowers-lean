import NetworkCommon
import ShortRows

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

abbrev Triple (H : Type) := H × H × H
abbrev X (d : ℕ) := Fin d → ℚ

def total (t : Triple H) := t.1 + t.2.1 + t.2.2

def shift (u : H × H) (t : Triple H) : Triple H :=
  (t.1 + u.1,t.2.1 + u.2,t.2.2 + (-(u.1+u.2)))

omit [Fintype H] in
lemma shift_total (u : H × H) (t : Triple H) : total (shift u t) = total t := by
  unfold total shift
  dsimp
  abel

def Match (K : ℝ) (B : H → H → V) (p : H → V) (x y : H) :=
  len (values (B x + B y - B (x+y) - p)) ≤ K

def Three (S : H → Prop) (t : Triple H) := S t.1 ∧ S t.2.1 ∧ S t.2.2

def Frame (K : ℝ) (B : H → H → V) (S : H → Prop) (p q r s : H → V) (t : Triple H) :=
  Three S t ∧ Match K B p t.1 t.2.1 ∧ Match K B q t.1 t.2.2 ∧
    Match K B r t.2.1 t.2.2 ∧ Match K B s (t.1+t.2.1) t.2.2

def Shifts (K : ℝ) (B : H → H → V) (u : H × H) (p q r : H → V) (t : Triple H) :=
  Match K B p t.1 u.1 ∧ Match K B q t.2.1 u.2 ∧ Match K B r t.2.2 (-(u.1+u.2))

def Tagged (n : ℕ) (K : ℝ) (W : Fin k → V) (Y : H → V) :=
  ∃ t : H → V, len (values t) ≤ K ∧ ∀ x, Box (2^n) W (Y x - t x)

variable [Module ℚ V]

abbrev Map (d : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] := X d →ₗ[ℚ] V

def sumMap (P : H → Map d V) (t : Triple H) : Map d V :=
  P t.1 + P t.2.1 + P t.2.2

def Observed (n : ℕ) (K : ℝ) (B : H → H → V) (S : H → Prop)
    (T : H → Vec d) (P : H → Map d V) (W : Fin k → V) :=
  ∀ a, S a → Tagged n K W (fun x => B a x - P a (Short.rat (T x)))

def TagsMap (n : ℕ) (K : ℝ) (W : Fin k → V) (T : H → Vec d) (D : Map d V) :=
  Tagged n K W (fun x => D (Short.rat (T x)))

def BoundedColumns (A : Finset V) (D : Map d V) :=
  ∀ i, D (Pi.single i 1) ∈ A

def Factors (D : Map d V) (A : Records.Forms (X d)) :=
  ∀ z ∈ A.dualCoannihilator, D z = 0

def Split (n : ℕ) (L : Finset V) (U : Fin k → V) (D : Map d V)
    (A₁ A₂ A₃ : Records.Forms (X d)) :=
  ∃ J₁ J₂ J₃ R : Map d V, D = J₁ + J₂ + J₃ + R ∧
    Factors J₁ A₁ ∧ Factors J₂ A₂ ∧ Factors J₃ A₃ ∧
    BoundedColumns L J₁ ∧ BoundedColumns L J₂ ∧ BoundedColumns L J₃ ∧
    ∀ i, Box (2^n) U (R (Pi.single i 1))

end Compare
end Cyclic.Network
end
