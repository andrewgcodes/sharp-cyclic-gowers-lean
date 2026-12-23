import OrdersDefs

noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

abbrev Idx (l : ℕ) := Fin (2^l)
abbrev Row (r : ℕ) (H V : Type) := (Fin r → H) → V
abbrev Tab (m r : ℕ) (H V : Type) := Row m H (H → Row r H V)

def slice (F : Row (m+1) H V) (t : H) : Row m H V := fun p => F (Fin.cons t p)

def PrefixErr [AddCommGroup V] : (m : ℕ) → ℕ → (V → Prop) → Row m H V → Prop
  | 0, _, E, F => E (F Fin.elim0)
  | m+1, l, E, F => ∃ P : Idx l → Row m H V, ∀ t, ∃ i, PrefixErr m l E (slice F t - P i)

variable [AddCommGroup H] [AddCommGroup V]

def PrefixOK : (m : ℕ) → ℕ → (V → Prop) → (V → Prop) → Row m H V → Prop
  | 0, _, R, _, F => R (F Fin.elim0)
  | m+1, l, R, E, F =>
    (∀ t, PrefixOK m l R E (slice F t)) ∧
    ∃ P : Idx l → Row m H V, (∀ i, PrefixOK m l R E (P i)) ∧
    ∀ t u, ∃ i, PrefixErr m l E (slice F t + slice F u - slice F (t+u) - P i)

def D (r l : ℕ) (F : Row r H V) := PrefixErr r l (fun v => v = 0) F
def A (r l : ℕ) (F : Row r H V) := PrefixOK r l (fun _ => True) (fun v => v = 0) F

def Regular (l : ℕ) (Y : H → V) :=
  ∃ P : Idx l → V, ∀ t u, ∃ i, Y t + Y u - Y (t+u) = P i

def Bottom (r l : ℕ) (F : H → Row r H V) :=
  Regular l F ∧ A r l (fun z x => F x z)

def BottomErr (r l : ℕ) (F : H → Row r H V) :=
  ∃ (P : Idx l → Row r H V) (k : H → Idx l), D r l (fun z x => F x z - P (k x) z)

def E (m r l : ℕ) (F : Tab m r H V) := PrefixErr m l (BottomErr r l) F
def B (m r l : ℕ) (F : Tab m r H V) := PrefixOK m l (Bottom r l) (BottomErr r l) F

omit [AddCommGroup H] in
theorem D_succ {F : Row (r+1) H V} : D (r+1) l F ↔
    ∃ P : Idx l → Row r H V, ∀ t, ∃ i, D r l (slice F t - P i) := Iff.rfl

theorem A_succ {F : Row (r+1) H V} : A (r+1) l F ↔
    (∀ t, A r l (slice F t)) ∧ ∃ P : Idx l → Row r H V, (∀ i, A r l (P i)) ∧
      ∀ t u, ∃ i, D r l (slice F t + slice F u - slice F (t+u) - P i) := Iff.rfl

omit [AddCommGroup H] in
theorem E_succ {F : Tab (m+1) r H V} : E (m+1) r l F ↔
    ∃ P : Idx l → Tab m r H V, ∀ t, ∃ i, E m r l (slice F t - P i) := Iff.rfl

theorem B_succ {F : Tab (m+1) r H V} : B (m+1) r l F ↔
    (∀ t, B m r l (slice F t)) ∧ ∃ P : Idx l → Tab m r H V, (∀ i, B m r l (P i)) ∧
      ∀ t u, ∃ i, E m r l (slice F t + slice F u - slice F (t+u) - P i) := Iff.rfl

omit [AddCommGroup H] in
theorem D_zero {F : Row 0 H V} : D 0 l F ↔ F Fin.elim0 = 0 := Iff.rfl
theorem A_zero {F : Row 0 H V} : A 0 l F := trivial
omit [AddCommGroup H] in
theorem E_zero {F : Tab 0 r H V} : E 0 r l F ↔ BottomErr r l (F Fin.elim0) := Iff.rfl
theorem B_zero {F : Tab 0 r H V} : B 0 r l F ↔ Bottom r l (F Fin.elim0) := Iff.rfl

end Cyclic.Orders.Ordered
end
