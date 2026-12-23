import OrdersOrderedCombine
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

variable [AddCommGroup V] [AddCommGroup U]

section
variable {F : Row r H V}

theorem D.mono (hF : D r l F) (h : l ≤ j) : D r j F :=
  hF.combine (D.zero (l := 0) (V := V)) h (fun a _ => a) (fun _ _ _ _ => rfl)

theorem D.map [Module ℚ V] [Module ℚ U] (hF : D r l F) (L : V →ₗ[ℚ] U) :
    D r l (fun p => L (F p)) :=
  hF.combine (D.zero (l := 0) (V := V)) le_rfl (fun a _ => L a) (fun _ _ _ _ => map_sub L _ _)

theorem D.prod {G : Row r H U} (hF : D r l F) (hG : D r j G) :
    D r (l+j) (fun p => (F p, G p)) :=
  hF.combine hG le_rfl Prod.mk (fun _ _ _ _ => rfl)

theorem D.add {G : Row r H V} (hF : D r l F) (hG : D r j G) :
    D r (l+j) (F+G) :=
  hF.combine hG le_rfl (· + ·) (by intro a b c d; dsimp only; abel)

theorem D.sub {G : Row r H V} (hF : D r l F) (hG : D r j G) :
    D r (l+j) (F-G) :=
  hF.combine hG le_rfl (· - ·) (by intro a b c d; dsimp only; abel)

end

section
variable {F : H → Row r H V}

theorem BottomErr.mono (hF : BottomErr r l F) (h : l ≤ j) : BottomErr r j F :=
  hF.combine (BottomErr.zero (l := 0) (V := V)) h (fun a _ => a) (fun _ _ _ _ => rfl)

theorem BottomErr.map [Module ℚ V] [Module ℚ U] (hF : BottomErr r l F) (L : V →ₗ[ℚ] U) :
    BottomErr r l (fun x z => L (F x z)) :=
  hF.combine (BottomErr.zero (l := 0) (V := V)) le_rfl (fun a _ => L a) (fun _ _ _ _ => map_sub L _ _)

theorem BottomErr.prod {G : H → Row r H U} (hF : BottomErr r l F) (hG : BottomErr r j G) :
    BottomErr r (l+j) (fun x z => (F x z, G x z)) :=
  hF.combine hG le_rfl Prod.mk (fun _ _ _ _ => rfl)

theorem BottomErr.add {G : H → Row r H V} (hF : BottomErr r l F) (hG : BottomErr r j G) :
    BottomErr r (l+j) (F+G) :=
  hF.combine hG le_rfl (· + ·) (by intro a b c d; dsimp only; abel)

theorem BottomErr.sub {G : H → Row r H V} (hF : BottomErr r l F) (hG : BottomErr r j G) :
    BottomErr r (l+j) (F-G) :=
  hF.combine hG le_rfl (· - ·) (by intro a b c d; dsimp only; abel)

end

section
variable {F : Tab m r H V}

theorem E.mono (hF : E m r l F) (h : l ≤ j) : E m r j F :=
  hF.combine (E.zero (l := 0) (V := V)) h (fun a _ => a) (fun _ _ _ _ => rfl)

theorem E.map [Module ℚ V] [Module ℚ U] (hF : E m r l F) (L : V →ₗ[ℚ] U) :
    E m r l (fun p x z => L (F p x z)) :=
  hF.combine (E.zero (l := 0) (V := V)) le_rfl (fun a _ => L a) (fun _ _ _ _ => map_sub L _ _)

theorem E.prod {G : Tab m r H U} (hF : E m r l F) (hG : E m r j G) :
    E m r (l+j) (fun p x z => (F p x z, G p x z)) :=
  hF.combine hG le_rfl Prod.mk (fun _ _ _ _ => rfl)

theorem E.add {G : Tab m r H V} (hF : E m r l F) (hG : E m r j G) :
    E m r (l+j) (F+G) :=
  hF.combine hG le_rfl (· + ·) (by intro a b c d; dsimp only; abel)

theorem E.sub {G : Tab m r H V} (hF : E m r l F) (hG : E m r j G) :
    E m r (l+j) (F-G) :=
  hF.combine hG le_rfl (· - ·) (by intro a b c d; dsimp only; abel)

end
variable [AddCommGroup H]

section
variable {F : H → V}

theorem Regular.mono (hF : Regular l F) (h : l ≤ j) : Regular j F :=
  hF.combine (Regular.zero (l := 0) (V := V)) h (fun a _ => a) (fun _ _ _ _ => rfl)

theorem Regular.map [Module ℚ V] [Module ℚ U] (hF : Regular l F) (L : V →ₗ[ℚ] U) :
    Regular l (fun x => L (F x)) :=
  hF.combine (Regular.zero (l := 0) (V := V)) le_rfl (fun a _ => L a) (fun _ _ _ _ => map_sub L _ _)

theorem Regular.prod {G : H → U} (hF : Regular l F) (hG : Regular j G) :
    Regular (l+j) (fun x => (F x, G x)) :=
  hF.combine hG le_rfl Prod.mk (fun _ _ _ _ => rfl)

theorem Regular.add {G : H → V} (hF : Regular l F) (hG : Regular j G) :
    Regular (l+j) (F+G) :=
  hF.combine hG le_rfl (· + ·) (by intro a b c d; dsimp only; abel)

theorem Regular.sub {G : H → V} (hF : Regular l F) (hG : Regular j G) :
    Regular (l+j) (F-G) :=
  hF.combine hG le_rfl (· - ·) (by intro a b c d; dsimp only; abel)

end

section
variable {F : Row r H V}

theorem A.mono (hF : A r l F) (h : l ≤ j) : A r j F :=
  hF.combine (A.zero (l := 0) (V := V)) h (fun a _ => a) (fun _ _ _ _ => rfl)

theorem A.map [Module ℚ V] [Module ℚ U] (hF : A r l F) (L : V →ₗ[ℚ] U) :
    A r l (fun p => L (F p)) :=
  hF.combine (A.zero (l := 0) (V := V)) le_rfl (fun a _ => L a) (fun _ _ _ _ => map_sub L _ _)

theorem A.prod {G : Row r H U} (hF : A r l F) (hG : A r j G) :
    A r (l+j) (fun p => (F p, G p)) :=
  hF.combine hG le_rfl Prod.mk (fun _ _ _ _ => rfl)

theorem A.add {G : Row r H V} (hF : A r l F) (hG : A r j G) :
    A r (l+j) (F+G) :=
  hF.combine hG le_rfl (· + ·) (by intro a b c d; dsimp only; abel)

theorem A.sub {G : Row r H V} (hF : A r l F) (hG : A r j G) :
    A r (l+j) (F-G) :=
  hF.combine hG le_rfl (· - ·) (by intro a b c d; dsimp only; abel)

end

section
variable {F : H → Row r H V}

theorem Bottom.mono (hF : Bottom r l F) (h : l ≤ j) : Bottom r j F :=
  hF.combine (Bottom.zero (l := 0) (V := V)) h (fun a _ => a) (fun _ _ _ _ => rfl)

theorem Bottom.map [Module ℚ V] [Module ℚ U] (hF : Bottom r l F) (L : V →ₗ[ℚ] U) :
    Bottom r l (fun x z => L (F x z)) :=
  hF.combine (Bottom.zero (l := 0) (V := V)) le_rfl (fun a _ => L a) (fun _ _ _ _ => map_sub L _ _)

theorem Bottom.prod {G : H → Row r H U} (hF : Bottom r l F) (hG : Bottom r j G) :
    Bottom r (l+j) (fun x z => (F x z, G x z)) :=
  hF.combine hG le_rfl Prod.mk (fun _ _ _ _ => rfl)

theorem Bottom.add {G : H → Row r H V} (hF : Bottom r l F) (hG : Bottom r j G) :
    Bottom r (l+j) (F+G) :=
  hF.combine hG le_rfl (· + ·) (by intro a b c d; dsimp only; abel)

theorem Bottom.sub {G : H → Row r H V} (hF : Bottom r l F) (hG : Bottom r j G) :
    Bottom r (l+j) (F-G) :=
  hF.combine hG le_rfl (· - ·) (by intro a b c d; dsimp only; abel)

end

section
variable {F : Tab m r H V}

theorem B.mono (hF : B m r l F) (h : l ≤ j) : B m r j F :=
  hF.combine (B.zero (l := 0) (V := V)) h (fun a _ => a) (fun _ _ _ _ => rfl)

theorem B.map [Module ℚ V] [Module ℚ U] (hF : B m r l F) (L : V →ₗ[ℚ] U) :
    B m r l (fun p x z => L (F p x z)) :=
  hF.combine (B.zero (l := 0) (V := V)) le_rfl (fun a _ => L a) (fun _ _ _ _ => map_sub L _ _)

theorem B.prod {G : Tab m r H U} (hF : B m r l F) (hG : B m r j G) :
    B m r (l+j) (fun p x z => (F p x z, G p x z)) :=
  hF.combine hG le_rfl Prod.mk (fun _ _ _ _ => rfl)

theorem B.add {G : Tab m r H V} (hF : B m r l F) (hG : B m r j G) :
    B m r (l+j) (F+G) :=
  hF.combine hG le_rfl (· + ·) (by intro a b c d; dsimp only; abel)

theorem B.sub {G : Tab m r H V} (hF : B m r l F) (hG : B m r j G) :
    B m r (l+j) (F-G) :=
  hF.combine hG le_rfl (· - ·) (by intro a b c d; dsimp only; abel)

end

theorem A.slice {F : Row (r+1) H V} (hf : A (r+1) l F) (t : H) :
    A r l (Ordered.slice F t) := (A_succ.mp hf).1 t

theorem B.slice {F : Tab (m+1) r H V} (hf : B (m+1) r l F) (t : H) :
    B m r l (Ordered.slice F t) := (B_succ.mp hf).1 t

theorem B.bottom {F : Tab m r H V} (hf : B m r l F) (p : Fin m → H) :
    Bottom r l (F p) := by
  induction m with
  | zero =>
    rw [Subsingleton.elim p Fin.elim0]
    exact B_zero.mp hf
  | succ m ih =>
    have hh := ih (hf.slice (p 0)) (Fin.tail p)
    rwa [Ordered.slice, Fin.cons_self_tail] at hh

end Cyclic.Orders.Ordered
end
