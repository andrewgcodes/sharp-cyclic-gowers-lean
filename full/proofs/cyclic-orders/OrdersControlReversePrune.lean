import OrdersControlReverseDefs
import OrdersMomentsPatterns
import OrdersDescentNPCandidates

/-! Keep a large set of cubes on which both the row and the variable
choice can be frozen at reciprocal-moderate probability. The exceptional
mass is charged once for the whole pattern. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j h a b L n d : ℕ}

namespace ReversePattern

lemma retain {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (E : X → Prop) (label : X → Y)
    {m r : ℕ} (he : eps n ≤ Cube.pr E) (hc : Fintype.card Y ≤ 2^m) (hr : n+1+m ≤ r) :
    ∃ E', (∀ x, E' x → E x) ∧ eps (n+1) ≤ Cube.pr E' ∧
      ∀ x, E' x → eps r ≤ Cube.pr (fun y => E y ∧ label y = label x) := by
  have : Nonempty Y := Nonempty.map label (inferInstance : Nonempty X)
  let E' := Moments.frequent E label (eps (n+1))
  have h (x) (hx : E' x) : E x := hx.1
  refine ⟨E',h,?_,fun x hx => (eps_le hr).trans (le_trans ?_ hx.2)⟩
  · have hf := Moments.rare E label _ (eps_pos (n+1)).le
    rw [split_pr E E' h] at he
    have hh : eps n = eps (n+1) + eps (n+1) := by unfold eps; rw [pow_succ];ring
    change Cube.pr (fun x => E x ∧ ¬E' x) ≤ eps (n+1) at hf
    linarith
  rw [show eps (n+1+m) = eps (n+1) / 2^m by rw [eps,eps,pow_add,div_div]]
  exact div_le_div_of_nonneg_left (eps_pos _).le (Counting.size_pos Y)
    (by unfold Counting.size; exact_mod_cast hc)

abbrev Pattern (k d L : ℕ) (S : Finset (H → ℝ)) :=
  Word k → (Fin d → Freeze.Digit L) × ↥S

omit [AddCommGroup H] in
lemma count {S : Finset (H → ℝ)} (hs : S.card ≤ 2^L) :
    Fintype.card (Pattern k d L S) ≤ 2^(((L+2)*d+L)*Fintype.card (Word k)) := by
  unfold Pattern
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,pow_mul,pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Freeze.card_rows _ _) hs) _

lemma cost {W : ℕ} (hL : 2 ≤ L) (hn : n ≤ L) (hd : d ≤ L) :
    n+1+((L+2)*d+L)*W ≤ L^(1+3*W+2) := by
  have h₀ : n+1 ≤ L^2 := by nlinarith
  have h₁ : (L+2)*d+L ≤ 3*L^2 := by nlinarith [Nat.mul_le_mul_left (L+2) hd]
  have h₂ : 1+3*W ≤ L^(1+3*W) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL _)
  rw [pow_add]
  exact (Nat.add_le_add h₀ (Nat.mul_le_mul_right W h₁)).trans
    (le_trans (by ring_nf; exact le_rfl : L^2+3*L^2*W ≤ (1+3*W)*L^2) (Nat.mul_le_mul_right _ h₂))

end ReversePattern

open ReversePattern in
theorem reverse_prune (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {d j L n : ℕ}
      {T : H → H → ℝ} {E : Params k H → Prop} {P : Fin d → H → ℝ},
      2 ≤ L → n ≤ L → d ≤ L → Choice j L T → eps n ≤ Cube.pr E →
      (∀ c, E c → ReverseHit k L P T c) →
      ∃ E', (∀ c, E' c → E c) ∧ eps (n+1) ≤ Cube.pr E' ∧
        ∃ z : Params k H → Word k → Fin d → ℤ, (∀ c w i, |z c w i| ≤ (2:ℤ)^L) ∧
          ∀ c, E' c → ReverseEq P (z c) (fun w => T (slot w c)) c ∧
          eps (L^C) ≤ Cube.pr (ReverseEq P (z c) (fun w => T (slot w c))) := by
  refine ⟨1+3*Fintype.card (Word k)+2,by omega,?_⟩
  intro H _ _ d j L n T E P hL hn hd hT he hit
  obtain ⟨S,hs,_,ht⟩ := hT
  have rows (c : Params k H) : ∃ z : Word k → Fin d → ℤ, (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧
      (E c → ReverseEq P z (fun w => T (slot w c)) c) := by
    by_cases h : E c
    · obtain ⟨z,hz,hz'⟩ := hit c h
      exact ⟨z,hz,fun _ => hz'⟩
    exact ⟨0,by intro w i; simp,fun hc => (h hc).elim⟩
  choose z hz hzero using rows
  let label : Params k H → Pattern k d L S := fun c w =>
    (fun i => ⟨z c w i,mem_Icc.mpr (abs_le.mp (hz c w i))⟩,⟨T (slot w c),ht _⟩)
  obtain ⟨E',hs',he',hr⟩ := retain E label he (count hs) (cost hL hn hd)
  refine ⟨E',hs',he',z,hz,fun c hc => ⟨hzero c (hs' c hc),(hr c hc).trans ?_⟩⟩
  apply Cube.pr_mono
  rintro y ⟨hy,hl⟩
  have ha : z y = z c := funext fun w => funext fun i =>
    congrArg (fun p => (p.1 i).val) (congrFun hl w)
  have hb : (fun w => T (slot w y)) = (fun w => T (slot w c)) :=
    funext fun w => congrArg (fun p => p.2.val) (congrFun hl w)
  rw [← ha,← hb]
  exact hzero y hy

#print axioms reverse_prune
end Cyclic.Orders.Agreement
end
