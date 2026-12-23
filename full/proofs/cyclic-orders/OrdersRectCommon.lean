import OrdersRectTrial

/-! A single projection for all three roles. Each application of the
observation theorem retains the earlier event before passing to a
common annihilator. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Sharp Sharp.Select Ordered Records
open Cube (values pr pr_mono)
open scoped Classical
set_option autoImplicit false

structure Tests (X I J U Z W : Type) [AddCommGroup U] [Module ℚ U]
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W] where
  one : Trial X I J U Z W
  two : Trial X I J U Z W
  three : Trial X I J U Z W

def fee : ℕ := cost + cost*cost + cost*(cost*cost)
lemma fee_pos : 1 ≤ fee := by decide

variable {H U Z W V X I J : Type} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup V] [Module ℚ V] {r n l : ℕ}

namespace Tests
variable (t : Tests X I J U Z W)

def stack (x : X) := (t.one.stack x).prod ((t.two.stack x).prod (t.three.stack x))

def hit (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ)
    (F : H → Row r H U) (x : X) :=
  t.one.Holds V n F x ∧ t.two.Holds V n F x ∧ t.three.Holds V n F x

lemma hit.mono {t : Tests X I J U Z W} {F : H → Row r H U} {x : X}
    (h : t.hit V n F x) (hn : n ≤ l) : t.hit V l F x :=
  ⟨h.1.mono hn,h.2.1.mono hn,h.2.2.mono hn⟩

variable [AddCommGroup H] [Fintype H] [Fintype I] [Fintype J] [Fintype X]
  [Nonempty I] [Nonempty J] [Nonempty X]

theorem common (V : Type) [AddCommGroup V] [Module ℚ V]
    {F : H → Row r H U} (hF : Bottom r n F) (hn : 1 ≤ n)
    {P : X → Prop} (hp : eps n ≤ pr P)
    (h : ∀ x, P x → BottomErr r n (fun y z => t.stack x (F y z))) :
    ∃ G : H → Row r H U, Bottom r n G ∧ BottomErr r (fee*n) (G-F) ∧
      eps (fee*n) ≤ pr (fun x => P x ∧ t.hit V (n+n) G x) := by
  have h₁ : n ≤ cost*n := Nat.le_mul_of_pos_left n (by decide)
  have h₂ : n ≤ cost*(cost*n) := h₁.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hrest (x : X) (hx : P x) : BottomErr r n
      (fun y z => (t.two.stack x (F y z),t.three.stack x (F y z))) :=
    (h x hx).map (LinearMap.snd ℚ (Z × W) ((Z × W) × (Z × W)))
  obtain ⟨A,hA,pA⟩ := t.one.step V hF hn le_rfl hp (fun x hx =>
    (h x hx).map (LinearMap.fst ℚ (Z × W) ((Z × W) × (Z × W))))
  obtain ⟨B,hB,pB⟩ := t.two.step V hF hn h₁ pA (fun x hx =>
    (hrest x hx.1).map (LinearMap.fst ℚ (Z × W) (Z × W)))
  obtain ⟨C,hC,pC⟩ := t.three.step V hF hn h₂ pB (fun x hx =>
    (hrest x hx.1.1).map (LinearMap.snd ℚ (Z × W) (Z × W)))
  have hAB := (joint_bound (values F) A B).trans
    (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity))
  have hABC : rangeSize (values F) (A ⊔ B ⊔ C) ≤ (2:ℝ)^(fee*n) := by
    refine (joint_bound (values F) _ _).trans
      ((mul_le_mul hAB hC (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
    rw [←pow_add,←pow_add,fee,add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
  obtain ⟨π,_,hpπ,hbot,herr⟩ := projected hF _ hABC
  refine ⟨fun y => π (F y),hbot,herr,(eps_mono ?_).trans (pC.trans (pr_mono ?_))⟩
  · rw [fee, add_mul,add_mul, mul_assoc, mul_assoc, mul_assoc]
    exact Nat.le_add_left _ _
  rintro x ⟨⟨⟨hx,ha⟩,hb⟩,hc⟩
  exact ⟨hx,ha.mono (le_sup_left.trans le_sup_left) _ hpπ,
    hb.mono (le_sup_right.trans le_sup_left) _ hpπ,hc.mono le_sup_right _ hpπ⟩

#print axioms common
end Tests
end Cyclic.Orders.Rect
end
