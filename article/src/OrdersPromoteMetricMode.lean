import OrdersPromoteShort
import OrdersMomentsCorrection

/-! Concentration with linear failure probability and additive cost.
One change in each independent coordinate suffices. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Repair
open Cube Finset Moments
open scoped Classical
set_option autoImplicit false
variable {k D E : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {η δ : ℝ} (B : Balls V)

lemma mask_cost {f : Steps k H → V}
    (h : ∀ i, pr (fun z : Steps k H × H => ¬B.near D (f (z.1 + pin i z.2) - f z.1)) ≤ δ)
    (u : Word k) :
    pr (fun z : Steps k H × Steps k H => ¬B.near (u.card * D)
      (f (z.1 + Moments.mask u z.2) - f z.1)) ≤ u.card * δ := by
  induction u using Finset.induction_on with
  | empty =>
    simp [Gowers.pr_expect,B.zero,show ∀ t : Steps k H, Moments.mask ∅ t = 0 by intro t; ext; simp [Moments.mask]]
  | @insert i u hi ih =>
    let p := fun z : Steps k H × Steps k H => (z.1 + Moments.mask u z.2,z.2 i)
    have hp (a b) : p (a+b) = p a + p b :=
      Prod.ext (by simp only [p,Prod.fst_add,Prod.snd_add,Moments.mask_add]; abel) rfl
    have hs : Function.Surjective p := fun z =>
      ⟨(z.1 - Moments.mask u (fun _ => z.2),fun _ => z.2),by simp [p]⟩
    have hf := (pr_hom p hp hs (fun z =>
      ¬B.near D (f (z.1 + pin i z.2) - f z.1))).le.trans (h i)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Nat.add_comm _ D,add_mul,one_mul]
    refine combine ih hf ?_
    intro z hx hy
    simp only [not_not,p,mask_insert hi,← add_assoc] at hx hy ⊢
    exact B.join hy hx

theorem center {f : Steps k H → V}
    (h : ∀ i, pr (fun z : Steps k H × H => ¬B.near D (f (z.1 + pin i z.2) - f z.1)) ≤ δ) :
    ∃ t, pr (fun u => ¬B.near (k*D) (f u - f t)) ≤ k * δ := by
  have hm := mask_cost B h univ
  simp only [card_univ,Fintype.card_fin,show ∀ t : Steps k H, Moments.mask univ t = t by
    intro t; ext; simp [Moments.mask]] at hm
  obtain ⟨t,ht⟩ := choose_slice (fun t u => ¬B.near (k*D) (f (t+u) - f t))
  exact ⟨t,(pr_add (fun u => ¬B.near (k*D) (f u - f t)) t).ge.trans (ht.trans hm)⟩

lemma loss {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f g : X → V} {Q : X → Y → V}
    (hm : ∀ x, pr (fun t => ¬B.near D (Q x t - f x)) ≤ 1/4)
    (hq : pr (fun z : X × Y => ¬B.near E (Q z.1 z.2 - g z.1)) ≤ η) :
    pr (fun x => ¬B.near (D+E) (f x - g x)) ≤ 2*η := by
  have h (x) (hx : ¬B.near (D+E) (f x - g x)) :
      1/2 ≤ pr (fun t => ¬B.near E (Q x t - g x)) := by
    refine le_trans ?_ (pr_mono (P := fun t => ¬(¬B.near D (Q x t - f x))) ?_)
    · rw [pr_not]
      linarith [hm x]
    intro t ht htg
    exact hx (B.join (B.symm (not_not.mp ht)) htg)
  have hh := (pr_partial (fun x => ¬B.near (D+E) (f x - g x))
    (fun x t => ¬B.near E (Q x t - g x)) h).trans hq
  linarith

def defect (r : Params k H → V) (i : Fin k) (c : Params k H) (b : H) :=
  r (grow i c b) - r c - r (tail i c b)

theorem row_center {r : Params k H → V}
    (hr : ∀ i c b, B.near D (defect r i c b))
    (hf : pr (fun c => ¬B.near E (r c)) ≤ η) (x : H) :
    ∃ u, pr (fun t : Steps k H => ¬B.near (k*(D+E)) (r (t,x) - u)) ≤ k * η := by
  have ht (i : Fin k) : pr (fun z : Steps k H × H =>
      ¬B.near (D+E) (r (z.1 + pin i z.2,x) - r (z.1,x))) ≤ η := by
    refine (pr_mono ?_).trans ((pr_anchored_tail i x _).le.trans hf)
    rintro ⟨t,b⟩ hn hb
    apply hn
    simpa only [defect,sub_add_cancel] using! B.triangle (hr i (t,x) b) hb
  obtain ⟨t,h⟩ := center B (f := fun h => r (h,x)) ht
  exact ⟨_,h⟩

lemma all_moves {P : Params k H → Prop}
    (hp : ∀ x, pr (fun h => ¬P (h,x)) ≤ η)
    (hs : volume k * η < 1) (c : Params k H) :
    ∃ t, ∀ u, P (move u c t) := by
  have hv (u : Word k) := (pr_shift_sub (fun t => ¬P (t,slot u c))
    (Moments.mask u c.1)).le.trans (hp (slot u c))
  have hu := pr_union_bound hv
  rw [size_word] at hu
  obtain ⟨t,ht⟩ := exists_not (hu.trans_lt hs)
  push Not at ht
  exact ⟨t,ht⟩

#print axioms center
#print axioms loss
#print axioms row_center
end Cyclic.Orders.Agreement.Repair
end
