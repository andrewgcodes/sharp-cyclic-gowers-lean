import OrdersRectInput

/-! Two independent labels, including all nuisance coordinates inside
the second label. The conclusion tests every map with the two kernel
inclusions. This leaves the output quotient free to be chosen later. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Sharp Sharp.Select Ordered Records
open Cube (values pr pr_mono)
open scoped Classical
set_option autoImplicit false

structure Trial (X I J U Z W : Type) [AddCommGroup U] [Module ℚ U]
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W] where
  e : X ≃ I × J
  left : I → U →ₗ[ℚ] Z
  right : J → U →ₗ[ℚ] W

variable {H U Z W V X I J : Type} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup V] [Module ℚ V] {r n l : ℕ}

namespace Trial
variable (t : Trial X I J U Z W)

def fst (x : X) := t.left (t.e x).1
def snd (x : X) := t.right (t.e x).2
def stack (x : X) := (t.fst x).prod (t.snd x)

def Holds (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ)
    (F : H → Row r H U) (x : X) :=
  ∀ M : U →ₗ[ℚ] V, (t.fst x).ker ≤ M.ker → (t.snd x).ker ≤ M.ker →
    D r n (fun z y => M (F y z))

def Covers (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ)
    (R : Forms (Row r H U)) (x : X) :=
  ∀ F : H → Row r H U, (∀ y, F y ∈ R.dualCoannihilator) → t.Holds V n F x

variable {t}
lemma Holds.mono {F : H → Row r H U} {x : X} (h : t.Holds V n F x) (hn : n ≤ l) :
    t.Holds V l F x := fun M a b => (h M a b).mono hn

lemma Covers.mono {A B : Forms (Row r H U)} {x : X} (h : t.Covers V n A x) (hab : A ≤ B) :
    t.Covers V n B x := by
  intro F hF
  apply h F
  intro y
  rw [Submodule.mem_dualCoannihilator]
  exact fun φ hφ => (Submodule.mem_dualCoannihilator _).mp (hF y) φ (hab hφ)

variable [AddCommGroup H] [Fintype H] [Fintype I] [Fintype J] [Fintype X]
  [Nonempty I] [Nonempty J] [Nonempty X]

theorem step (V : Type) [AddCommGroup V] [Module ℚ V]
    (t : Trial X I J U Z W) {F : H → Row r H U} (hF : Bottom r n F) (hn : 1 ≤ n)
    (hl : n ≤ l) {P : X → Prop} (hp : eps l ≤ pr P)
    (h : ∀ x, P x → BottomErr r n (fun y z => t.stack x (F y z))) :
    ∃ R : Forms (Row r H U), rangeSize (values F) R ≤ (2:ℝ)^(cost*l) ∧
      eps (cost*l) ≤ pr (fun x => P x ∧ t.Covers V (n+n) R x) := by
  choose A ha hA using fun i => cut F (t.left i) n V
  choose B hb hB using fun j => cut F (t.right j) n V
  have h₂ : (2:ℝ)^n ≤ 2^l := pow_le_pow_right₀ (by norm_num) hl
  obtain ⟨R,hR,hp'⟩ := observe F (hn.trans hl) (hF.1.mono hl) (fun i => (A i).dualAnnihilator)
    (fun j => (B j).dualAnnihilator) (fun i => (ha i).trans h₂)
    (fun j => (hb j).trans h₂) t.e P hp
  refine ⟨R,hR,hp'.trans (pr_mono ?_)⟩
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,?_⟩
  intro Y hy M hm₁ hm₂
  have hxy (y : H) : Y y ∈ (A (t.e x).1 ⊔ B (t.e x).2) := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := A (t.e x).1 ⊔ B (t.e x).2),Submodule.dualAnnihilator_sup_eq,
      Submodule.mem_dualCoannihilator]
    exact fun φ hφ => (Submodule.mem_dualCoannihilator _).mp (hy y) φ (hx' hφ)
  choose Y₁ h₁ Y₂ h₂ hsum using fun y => Submodule.mem_sup.mp (hxy y)
  have e₁ := hA (t.e x).1 ((h x hx).map (LinearMap.fst ℚ Z W)) Y₁ h₁ M hm₁
  have e₂ := hB (t.e x).2 ((h x hx).map (LinearMap.snd ℚ Z W)) Y₂ h₂ M hm₂
  have he : (fun z y => M (Y y z)) =
      (fun z y => M (Y₁ y z)) + (fun z y => M (Y₂ y z)) := by
    funext z y
    rw [← hsum y,Pi.add_apply,map_add]
    rfl
  rw [he]
  exact e₁.add e₂

#print axioms step
end Trial
end Cyclic.Orders.Rect
end
