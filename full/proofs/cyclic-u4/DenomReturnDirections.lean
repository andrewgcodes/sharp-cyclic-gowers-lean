import DenomReturnTail
import ShortLift

/-! Choose fixed shifts for the seven other vertices, and freeze a
single function with small additive defect on the resulting set. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G : Type} [AddCommGroup G] [Fintype G] {f g : G → ℝ}

def other (B : G → Prop) (x : G) (t : Trip G) :=
  ∀ i, i ≠ base → B (vertex i (x,t))

theorem many_other (B : G → Prop) (hb : pr (fun z => ¬ B z) ≤ 1/100) (x : G) :
    1/2 ≤ pr (other B x) := by
  let R := fun (i : {i : Idx // i ≠ base}) (t : Trip G) => ¬ B (vertex i (x,t))
  have hr (i) : pr (R i) ≤ 1/100 :=
    (uniform_vertex (fun z => ¬ B z) x i i.property).le.trans hb
  have h := pr_union_bound hr
  rw [count_nonbase] at h
  have he : pr (fun t => ¬ other B x t) ≤ 7*(1/100) := by
    apply le_trans _ h
    apply pr_mono
    intro t ht
    unfold other at ht
    push Not at ht
    obtain ⟨i,hi,hf⟩ := ht
    exact ⟨⟨i,hi⟩,hf⟩
  rw [pr_not] at he
  linarith only [he]

theorem directions (A B : G → Prop) (ha : 1/2^l ≤ pr A)
    (hb : pr (fun z => ¬ B z) ≤ 1/100) :
    ∃ t : Trip G, 1/2^(l+1) ≤ pr (fun x => A x ∧ other B x t) := by
  let R := fun x t => A x ∧ other B x t
  have h : pr A * (1/2) ≤ pr (fun u : Box G => R u.1 u.2) :=
    pr_partial A R (fun x hx => (many_other B hb x).trans (pr_mono fun _ hh => ⟨hx,hh⟩))
  rw [pr_pair_rev R] at h
  obtain ⟨t,ht⟩ := good_avg (fun t => pr (fun x => R x t))
  refine ⟨t, le_trans ?_ (h.trans ht)⟩
  conv_lhs => rw [pow_succ,← one_mul (1:ℝ),← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 1/2)

def linBits (l : ℕ) := l^700000+l^5000000

theorem lift_data (hl : 2 ≤ l) (hp : Nat.Prime p) (ht : 2^(l^50) < p)
    (hann : ∀ x : G, p^e • x = 0) (hf : len (defects f) ≤ 2^l) :
    ∃ d ≤ l^700000, ∃ (z : G → Fin d → ℚ) (L : (Fin d → ℚ) →ₗ[ℚ] ℝ) (t : G → ℝ),
      (∀ i, Lift (l^5000000) (fun x => z x i)) ∧ Few (2000000*l) t ∧
      ∀ x, f x = L (z x) + t x := by
  obtain ⟨d,hd,z,L,t,_,hz,hi,_,ht,_,he⟩ := Short.Lift.linear_lifts hl hp ht hann f hf
  exact ⟨d,hd,z,L,t,fun i => ⟨fun x => hz x i,fun x y => hi x y i⟩,ht,he⟩

def gapCost (l : ℕ) := 12*l+12*l
def firstLoss (l : ℕ) := l+1+gapCost l

theorem freeze_gap (A B : G → Prop) (ha : 1/2^l ≤ pr A) (hb : pr (fun z => ¬ B z) ≤ 1/100)
    (hf : Frame (5*l) (delta f)) (hg : Frame l (fun z => f z-g z)) :
    ∃ (t : Trip G) (w : G → ℝ), len (defects w) ≤ 2^(gapCost l) ∧
      1/2^(firstLoss l) ≤ pr (fun x => (A x ∧ other B x t) ∧ w x = gap f g (x,t)) := by
  obtain ⟨t,hh⟩ := directions A B ha hb
  obtain ⟨w,hw,he⟩ := ((frame_gap hf hg).slice t).freeze hh
  exact ⟨t,w,hw,he⟩

#print axioms freeze_gap
#print axioms lift_data
end Cyclic.Denom.Return
end
