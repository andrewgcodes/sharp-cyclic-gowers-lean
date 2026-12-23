import OrdersRectCommon
import OrdersRectDiff
import OrdersOrderedLift
import OrdersOrderedMass

/-! Prefix averaging and assembly of a common table independent of all
rectangle labels. The empty prefix uses the same argument. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Sharp Ordered Partners
open Cube (pr pr_mono pr_partial)
open scoped Classical
set_option autoImplicit false

variable {H U Z W X I J : Type} [AddCommGroup H] [Fintype H]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]
  [AddCommGroup W] [Module ℚ W] [Fintype X] [Nonempty X]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {r m n : ℕ}

lemma difference (T : Tab m r H U) (hT : B m r n T)
    (P : X → Prop) (hP : eps n ≤ pr P) (C : X → U →ₗ[ℚ] Z)
    (hC : ∀ x, P x → E m r n (fun p y z => C x (T p y z))) :
    ∃ G : Tab m r H U, B m r (2^m*n) G ∧ E m r 0 (T-G) ∧
      eps (2^m*n) ≤ pr (fun w : (Fin m → H) × X =>
        P w.2 ∧ BottomErr r (2^m*n) (fun y z => C w.2 (G w.1 y z))) := by
  let R (x : X) (p : (Fin m → H) × (Fin m → H)) := P x ∧
    BottomErr r (2^m*n) (fun y z => C x (sweep p.1 T p.2 y z))
  have hr (x : X) (hx : P x) : eps (loss m * n) ≤ pr (R x) := by
    refine (sweep_mass (hC x hx)).trans (pr_mono ?_)
    intro p hp
    rw [sweep_map p.1 (C x) T] at hp
    exact ⟨hx,hp⟩
  have he : n + loss m*n = 2^m*n := by
    have h : 1 + loss m = 2^m := by
      have : 0 < (2:ℕ)^m := by positivity
      unfold loss
      omega
    rw [←h,add_mul,one_mul]
  have h := (mul_le_mul_of_nonneg_right hP (Select.eps_pos _).le).trans (pr_partial P R hr)
  rw [Select.eps_mul,he] at h
  let e : (Fin m → H) × (Fin m → H) × X ≃ X × (Fin m → H) × (Fin m → H) :=
    (Equiv.prodAssoc ..).symm.trans (Equiv.prodComm ..)
  rw [← reparam e (fun z => R z.1 z.2)] at h
  obtain ⟨q,hq⟩ := choose_fibre h
  exact ⟨sweep q T,sweep_B q hT,discard q T,hq⟩

namespace Tests

def price (m : ℕ) := 7*(fee*2)*2^m
lemma price_pos (m : ℕ) : 1 ≤ price m := by
  have hf := fee_pos
  unfold price
  exact Nat.succ_le_of_lt (by positivity)

variable (t : Tests X I J U Z W)

theorem restore (V : Type) [AddCommGroup V] [Module ℚ V]
    (F : Tab m r H U) (hF : B m r n F) (hn : 1 ≤ n)
    (P : X → Prop)
    (hp : eps n ≤ pr (fun w : (Fin m → H) × X =>
      P w.2 ∧ BottomErr r n (fun y z => t.stack w.2 (F w.1 y z)))) :
    ∃ G : Tab m r H U, B m r (7*(fee*(2*n))) G ∧ E m r (fee*(2*n)) (G-F) ∧
      eps (2*n + fee*(2*n)) ≤ pr (fun w : (Fin m → H) × X =>
        P w.2 ∧ t.hit V (2*n+2*n) (G w.1) w.2) := by
  let Q := fun p x => P x ∧ BottomErr r n (fun y z => t.stack x (F p y z))
  let R := fun p => eps (2*n) ≤ pr (Q p)
  have hR := prune_both (P := fun w : (Fin m → H) × X => Q w.1 w.2) (l := n) hn hp
  have hd (p : Fin m → H) : ∃ G : H → Row r H U,
      Bottom r (2*n) G ∧ BottomErr r (fee*(2*n)) (G-F p) ∧
      (R p → eps (fee*(2*n)) ≤ pr (fun x => P x ∧ t.hit V (2*n+2*n) G x)) := by
    have hb := (hF.bottom p).mono (by omega : n ≤ 2*n)
    by_cases h : R p
    · obtain ⟨G,hg,he,hg'⟩ := t.common V hb (by omega) (P := Q p) h
        (fun _ hx => hx.2.mono (by omega))
      exact ⟨G,hg,he,fun _ => hg'.trans (pr_mono fun _ hx => ⟨hx.1.1,hx.2⟩)⟩
    · exact ⟨F p,hb,by rw [sub_self]; exact BottomErr.zero,fun hh => (h hh).elim⟩
  choose G hg he hg' using hd
  have hm : 2*n ≤ fee*(2*n) := Nat.le_mul_of_pos_left _ fee_pos
  obtain ⟨hb,he'⟩ := B.replace_bottom (G := G)
    (hF.mono ((by omega : n ≤ 2*n).trans hm)) (fun p => (hg p).mono hm) he
  refine ⟨G,hb,he',?_⟩
  rw [← Select.eps_mul]
  exact (mul_le_mul_of_nonneg_right hR (Select.eps_pos _).le).trans (pr_partial R (fun p x => P x ∧ t.hit V (2*n+2*n) (G p) x) hg')

theorem prepare (V : Type) [AddCommGroup V] [Module ℚ V]
    (T : Tab m r H U) (hT : B m r n T) (hn : 1 ≤ n)
    (P : X → Prop) (hP : eps n ≤ pr P)
    (hC : ∀ x, P x → E m r n (fun p y z => t.stack x (T p y z))) :
    ∃ G : Tab m r H U, B m r (price m*n) G ∧ E m r (price m*n) (T-G) ∧
      eps (price m*n) ≤ pr (fun w : (Fin m → H) × X =>
        P w.2 ∧ t.hit V (price m*n) (G w.1) w.2) := by
  obtain ⟨F,hF,he,hp⟩ := difference T hT P hP t.stack hC
  obtain ⟨G,hG,hge,hg⟩ := t.restore V F hF (hn.trans (Nat.le_mul_of_pos_left _ (by positivity))) P hp
  rw [price,mul_assoc,mul_assoc,mul_assoc]
  have hm : 2*(2^m*n) ≤ fee*(2*(2^m*n)) := Nat.le_mul_of_pos_left _ fee_pos
  refine ⟨G,hG,?_,(Select.eps_mono (m := 2*(2^m*n) + fee*(2*(2^m*n))) (by omega)).trans (hg.trans (pr_mono ?_))⟩
  · have h := he.sub hge
    rw [sub_sub_sub_cancel_right] at h
    exact h.mono (by omega)
  · exact fun _ hx => ⟨hx.1,hx.2.mono (by omega)⟩

#print axioms prepare
end Tests
end Cyclic.Orders.Rect
end
