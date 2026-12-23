import OrdersPromoteMetricMode

/-! A terminal alphabet can be repaired directly: at every base take
a typical alternating sum, using the change of one random coordinate.
Only bases whose representative is outside a slightly larger alphabet
need correction. The loss is at most twice the original failure mass. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Cube Finset Moments
open scoped Classical
set_option autoImplicit false
variable {k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] {η : ℝ}

namespace Repair

lemma cutoff (A : ℝ) {C : ℕ} (hC : 4*A ≤ C) (hη : 0 ≤ η)
    (hs : C*η ≤ 1) : A*η ≤ 1/4 := by
  have := (mul_le_mul_of_nonneg_right hC hη).trans hs
  linarith

lemma terminal (q : H → V) (B : Balls V)
    (hs : k * η ≤ 1/4) (hu : volume k * (k * η) < 1)
    (hq : pr (fun c : Params k H => ¬B.near 1 (diff univ q c)) ≤ η) :
    ∃ g : H → V, pr (fun x => g x ≠ q x) ≤ 2*η ∧
      ∀ c : Params k H, B.near (2^k*(k+(k+1))) (diff univ g c) := by
  let r : Params k H → V := diff univ q
  have hd (i : Fin k) (c : Params k H) (b) : B.near 0 (defect r i c b) := by
    have he := diff_split univ q i c b
    simp only [Split,mem_univ,if_true] at he
    rw [defect,show r (grow i c b) = r c + r (tail i c b) from he,add_sub_cancel_left,sub_self]
    exact B.zero _
  choose a ha using row_center B hd hq
  simp only [zero_add,mul_one] at ha
  let z := fun x => if B.near (k+1) (a x) then 0 else a x
  have hz (x) : B.near (k+1) (a x - z x) := by
    unfold z
    split
    · rwa [sub_zero]
    rw [sub_self]; exact B.zero _
  refine ⟨q-z,?_,?_⟩
  · have hp : pr (fun p : H × Steps k H => ¬B.near 1 (r (p.2,p.1) - 0)) ≤ η := by
      simp only [sub_zero]
      exact (pr_iso (Equiv.prodComm _ _) (fun c => ¬B.near 1 (r c))).le.trans hq
    have hl := loss B (Q := fun x t => r (t,x)) (f := a) (g := fun _ => 0)
      (fun x => (ha x).trans hs) hp
    simp only [sub_zero] at hl
    exact (pr_mono fun x hx he => hx (by simp [z,he])).trans hl
  intro c
  obtain ⟨t,ht⟩ := all_moves (P := fun c => B.near k (r c - a c.2)) ha hu c
  rw [diff_sub,← predict_exact (diff_split univ q) c t,diff,predict,← signed_sub]
  exact signed_near B _ fun u => B.join (ht u) (hz (slot u c))

end Repair

theorem alphabet_repair (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
      (q : H → V) (S : Set V) {η : ℝ}, 0 ≤ η → C*η ≤ 1 →
        pr (fun c : Params k H => alt (fun w => q (slot w c)) ∉ S) ≤ η →
        ∃ g : H → V, pr (fun x => g x ≠ q x) ≤ C*η ∧
          ∀ c : Params k H, ShortSum S C (alt (fun w => g (slot w c))) := by
  let C := 2 + 4*k + 4*2^k*k + 2^k*(k+(k+1))
  refine ⟨C,by unfold C; omega,?_⟩
  intro H V _ _ _ q S η hη hs hq
  have h₁ : k * η ≤ 1/4 :=
    Repair.cutoff _ (by exact_mod_cast (show 4*k ≤ C by unfold C; omega)) hη hs
  have h₂ : volume k * (k * η) < 1 := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt (Repair.cutoff _ _ hη hs)
      (by norm_num)
    unfold volume
    rw [← mul_assoc]
    exact_mod_cast (show 4*2^k*k ≤ C by unfold C; omega)
  have hh : pr (fun c : Params k H => ¬(ShortSum.balls S).near 1 (diff univ q c)) ≤ η := by
    refine (pr_mono ?_).trans hq
    intro c hbad h
    rw [diff,signed_full] at hbad
    exact hbad (ShortSum.one h)
  obtain ⟨g,hg,hu⟩ := Repair.terminal q (ShortSum.balls S) h₁ h₂ hh
  refine ⟨g,hg.trans (mul_le_mul_of_nonneg_right ?_ hη),fun c => ?_⟩
  · exact_mod_cast (show 2 ≤ C by unfold C; omega)
  have hh' := hu c
  rw [diff,signed_full] at hh'
  exact ShortSum.mono hh' (by unfold C; omega)

#print axioms alphabet_repair
end Cyclic.Orders.Agreement
end
