import OrdersRectMetricClip

/-! Successive intersections at a fixed remaining prefix. All
unconditioned indices have their original product law. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Records Coefficients Short
open Cube (values pr pr_mono)
open scoped Classical
set_option autoImplicit false

variable {H I J X V Z W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W]
  {d n r L t : ℕ}

def Hit (C : Balls V) (t L n : ℕ) (a : Tests X I J (Q d) Z W)
    (G : H → Row r H (Q d)) (x : X) :=
  Test C t L n a.one G x ∧ Test C t L n a.two G x ∧ Test C t L n a.three G x

variable [AddCommGroup H] [Fintype H] [Fintype I] [Fintype J] [Fintype X]
  [Nonempty I] [Nonempty J] [Nonempty X]

def rowTags (n : ℕ) := n + (fee*n + fee*n + fee*n)

theorem common {C : Balls V} (hC : Lift.Stable C) (t : ℕ) (a : Tests X I J (Q d) Z W)
    {F : H → Row r H (Q d)} (hF : RowOK r n L F) (hn : 1 ≤ n) (hL : 2 ≤ L) (hd : d ≤ L)
    {P : X → Prop} (hp : eps n ≤ pr P)
    (h : ∀ x, P x → BottomErr r n (fun y z => a.stack x (F y z))) :
    ∃ G : H → Row r H (Q d), RowOK r (rowTags n) (L+L+1) G ∧
      BottomErr r (fee*n) (G-F) ∧ eps (fee*n) ≤ pr (fun x => P x ∧ Hit C t L n a G x) := by
  obtain ⟨e,he,Y,U,hY,hy,hu⟩ := hF.short
  have h₁ : n ≤ cost*n := Nat.le_mul_of_pos_left n (by decide)
  have h₂ : n ≤ cost*(cost*n) := h₁.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hrest (x : X) (hx : P x) : BottomErr r n
      (fun y z => (a.two.stack x (F y z),a.three.stack x (F y z))) :=
    (h x hx).map (LinearMap.snd ℚ (Z × W) ((Z × W) × (Z × W)))
  obtain ⟨R,hR,pR⟩ := step hC t a.one U hu hY hn hL hd he hy hF.small le_rfl hp
    (fun x hx => (h x hx).map (LinearMap.fst ℚ (Z × W) ((Z × W) × (Z × W))))
  obtain ⟨S,hS,pS⟩ := step hC t a.two U hu hY hn hL hd he hy hF.small h₁ pR
    (fun x hx => (hrest x hx.1).map (LinearMap.fst ℚ (Z × W) (Z × W)))
  obtain ⟨T,hT,pT⟩ := step hC t a.three U hu hY hn hL hd he hy hF.small h₂ pS
    (fun x hx => (hrest x hx.1.1).map (LinearMap.snd ℚ (Z × W) (Z × W)))
  have hRS := (joint_bound (values Y) R S).trans
    (mul_le_mul hR hS (Nat.cast_nonneg _) (by positivity))
  have hRST : rangeSize (values Y) (R ⊔ S ⊔ T) ≤ (2:ℝ)^(fee*n) := by
    refine (joint_bound (values Y) _ _).trans
      ((mul_le_mul hRS hT (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
    rw [←pow_add,←pow_add,fee,add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
  obtain ⟨G,hg,hs,hg',herr⟩ := anchor hF U hu hY hy he _ hRST
  refine ⟨fun y => U (G y),hg',herr,(Select.eps_mono ?_).trans (pT.trans (pr_mono ?_))⟩
  · rw [fee, add_mul,add_mul, mul_assoc, mul_assoc, mul_assoc]
    exact Nat.le_add_left _ _
  rintro x ⟨⟨⟨hx,h₁⟩,h₂⟩,h₃⟩
  exact ⟨hx,h₁.mono (le_sup_left.trans le_sup_left) G hg hs,
    h₂.mono (le_sup_right.trans le_sup_left) G hg hs,h₃.mono le_sup_right G hg hs⟩

#print axioms common
end Cyclic.Orders.Rect.Metric
end
