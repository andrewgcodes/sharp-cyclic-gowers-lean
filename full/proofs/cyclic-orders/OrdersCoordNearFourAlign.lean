import OrdersCoordNearFourInterface
import OrdersCoordNearFourTent

/-! The matching relation uses just the old visible and hidden lifts.
The integer separation lemma makes the choice independent of the clock.
Unused indices lie beyond the taper. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open Finset
open scoped Classical
set_option autoImplicit false

private lemma partial_bijection {I J : Type} [Fintype I] [Fintype J] (P : I → J → Prop)
    (hl : ∀ i j k, P i j → P i k → j = k) (hr : ∀ i j k, P i k → P j k → i = j) :
    ∃ (s : Finset I) (t : Finset J) (e : s ≃ t),
      (∀ i, i ∉ s → ¬∃ j, P i j) ∧ (∀ j, j ∉ t → ¬∃ i, P i j) ∧
      ∀ i : s, P i (e i) := by
  let s := univ.filter fun i => ∃ j, P i j
  let t := univ.filter fun j => ∃ i, P i j
  have h (i : ↥s) : ∃ j : ↥t, P i j := by
    obtain ⟨j,hj⟩ := (mem_filter.mp i.property).2
    exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,i,hj⟩⟩,hj⟩
  choose f hf using h
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      apply Subtype.ext
      exact hr _ _ _ (hf i) (by rw [he]; exact hf j)
    intro j
    obtain ⟨i,hi⟩ := (mem_filter.mp j.property).2
    let x : ↥s := ⟨i,mem_filter.mpr ⟨mem_univ _,j,hi⟩⟩
    exact ⟨x,Subtype.ext (hl _ _ _ (hf x) hi)⟩
  exact ⟨s,t,Equiv.ofBijective f hb,fun i hi he => hi (mem_filter.mpr ⟨mem_univ _,he⟩),
    fun j hj he => hj (mem_filter.mpr ⟨mem_univ _,he⟩),hf⟩

variable {r s p N m : ℕ} [NeZero p] {G : Gate r s} {v v' : Vec r}
  {t t' : ZMod p} {d R : ℝ}

lemma Transport.partner {a : G.Entry N v} (h : G.Transport t v' t' a.val d)
    (hd : 2*d < 1) (ha : ‖a.val‖ < 2*(2:ℝ)^N) :
    ∃ b : G.Entry N v', ‖b.val-a.val‖ ≤ d := by
  obtain ⟨b,_,hb,hb',_⟩ := h 0
    (by rw [Int.cast_zero,add_zero,abs_of_nonneg (grid_scale t).1]; exact (grid_scale t).2.le)
  exact ⟨⟨b,hb,(norm_le_norm_sub_add b a.val).trans (by linarith)⟩,hb'⟩

def Supports (G : Gate r s) (N : ℕ) (v : Vec r) (t : ZMod p)
    (v' : Vec r) (t' : ZMod p) (d : ℝ) :=
  ∀ a : G.Entry N v, G.Transport t v' t' a.val d

lemma align {S : Type} (hm : (N+3)*(r+s) ≤ m) (z z' : S → ZMod p)
    (hout : G.Supports N v t v' t' d) (hin : G.Supports N v' t' v t d)
    (hs : ∀ i, G.Supports N v (z i) v' (z' i) d)
    (hd : 2*d < 1) (hR : 1 ≤ R) (hb : 2*(2:ℝ)^N+1 ≤ R)
    {δ : ℝ} (hδ : d ≤ δ) (hδ' : 50*cost r s R*d ≤ δ) :
    let A := G.candidate N hm v
    let A' := G.candidate N hm v'
    Selector.Matching ((2:ℝ)^N) δ A.y A'.y
      (fun i l => phi (A.α i) (z l)) (fun i l => phi (A'.α i) (z' l))
      (fun i => phi (A.α i) t) (fun i => phi (A'.α i) t') := by
  let P := fun (a : G.Entry N v) (b : G.Entry N v') => ‖b.val-a.val‖ ≤ d
  have hl (a b c) (hab : P a b) (hac : P a c) : b = c :=
    Subtype.ext (matched_unique b.property.1 c.property.1 hab hac hd)
  have hr (a b c) (hac : P a c) (hbc : P b c) : a = b :=
    Subtype.ext (matched_unique a.property.1 b.property.1
      ((norm_sub_rev _ _).trans_le hac) ((norm_sub_rev _ _).trans_le hbc) hd)
  obtain ⟨I,J,e,hI,hJ,he⟩ := partial_bijection P hl hr
  refine ⟨I,J,e,?_,?_,?_⟩
  · intro i hi
    exact le_of_not_gt fun h => hI i hi ((hout i).partner hd h)
  · intro j hj
    refine le_of_not_gt fun h => hJ j hj ?_
    obtain ⟨i,hi⟩ := (hin j).partner hd h
    exact ⟨i,(norm_sub_rev _ _).trans_le hi⟩
  intro i
  let a : G.Entry N v := i.val
  let b : G.Entry N v' := (e i).val
  have hnear : ‖b.val-a.val‖ ≤ d := he i
  have ha := a.property.2.trans hb
  have hbb := b.property.2.trans hb
  have hnorm : |‖a.val‖ - ‖b.val‖| ≤ δ :=
    (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (hnear.trans hδ))
  exact ⟨hnorm,fun l => ((hs l a).eval b.property.1 hd hnear hR ha hbb).trans hδ',
    ((hout a).eval b.property.1 hd hnear hR ha hbb).trans hδ'⟩

#print axioms align
end Cyclic.Orders.NearFour.Gate
