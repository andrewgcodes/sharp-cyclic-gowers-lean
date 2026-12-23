import OrdersGowersAgreementMark

/-! Prune incoming neighbourhoods according to their bad common
out-neighbours. A squared lower bound on retained cube mass follows
by averaging over the initial vertex of the marked cubes. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Start
open Finset Completion Sharp
open Cube (pr pr_mono pr_pair pr_pair_rev pr_range bad clean)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

lemma marked_le (P : Params (d+1) H → Prop) (E : H → H → Prop) (x : H) :
    pr (fun h => marked P E (h,x)) ≤ pr (E x) := by
  apply (pr_mono (Q := fun h : Fin (d+1) → H => E x (x+h 0)) (fun _ h => h.2)).trans
  rw [← iso (Fin.consEquiv (fun _ : Fin (d+1) => H))]
  change pr (fun t : H × (Fin d → H) => E x (x+(Fin.cons t.1 t.2 : Fin (d+1) → H) 0)) ≤ _
  simp only [Fin.cons_zero]
  rw [Cube.pr_pad (fun y => E x (x+y)),Cube.pr_add]

lemma trim (E : H → H → Prop) {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (x : H) :
    pr (E x) ≤ pr (fun t => clean E θ (ρ*θ) t x) + ρ := by
  rw [Cube.pr_num,Cube.pr_num,div_le_iff₀ (Counting.size_pos H),add_mul,
    div_mul_cancel₀ _ (Counting.size_pos H).ne']
  exact Cube.trim E θ ρ hθ hρ x

theorem restrict (P : Params (d+1) H → Prop) (E : H → H → Prop) {θ ρ : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hm : 2*ρ ≤ pr (marked P E)^2) :
    ∃ t, ρ ≤ pr (fun z : Params (d+1) H => P z ∧ clean E θ (ρ*θ) t z.2) := by
  let p (x : H) := pr (fun h => marked P E (h,x))
  let Y (x t : H) := if clean E θ (ρ*θ) t x then p x else 0
  let μ := Law.unif H
  have ht (x : H) : p x ^ 2 ≤ μ.avg (Y x) + ρ := by
    have hh : μ.avg (Y x) = p x * pr (fun t => clean E θ (ρ*θ) t x) := by
      unfold pr Law.probability μ
      rw [← Law.avg_smul]
      apply Law.avg_congr
      intro t _
      simp [Y,mul_ite]
    have hb : 0 ≤ p x ∧ p x ≤ 1 := pr_range _
    rw [hh,sq]
    apply (mul_le_mul_of_nonneg_left ((marked_le P E x).trans (trim E hθ hρ x)) hb.1).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left hρ.le hb.2)
  rw [pr_pair_rev (fun h x => marked P E (h,x))] at hm
  have hs : 2*ρ ≤ μ.avg (fun x => μ.avg (Y x) + ρ) :=
    (hm.trans (Law.avg_sq μ p)).trans (μ.avg_mono (fun x _ => ht x))
  rw [Law.avg_add,Law.avg_const,Law.avg_swap μ μ Y] at hs
  obtain ⟨t,_,ht'⟩ := exists_max_image univ (fun t => μ.avg (fun x => Y x t)) univ_nonempty
  have hmax := hs.trans (add_le_add (μ.avg_of_le (fun t _ => ht' t (mem_univ _))) le_rfl)
  refine ⟨t,le_trans (show ρ ≤ μ.avg (fun x => Y x t) by linarith) ?_⟩
  rw [pr_pair_rev (fun h x => P (h,x) ∧ clean E θ (ρ*θ) t x)]
  apply μ.avg_mono
  intro x _
  unfold Y
  split
  next hc => exact pr_mono fun _ h => ⟨h.1,hc⟩
  exact (pr_range _).1

theorem anchor {A : H → Prop} {q : H → ℝ} {E : H → H → Prop}
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hm : 2*ρ ≤ pr (marked (exactCube (d:=d+1) A q) E)^2) :
    ∃ V : H → Prop, (∀ x, V x → A x) ∧
      ρ^(2^(d+1)) ≤ pr (exactCube (d:=d+1) V q) ∧
      ∀ x, V x → pr (fun y => V y ∧ bad E (ρ*θ) x y) ≤ θ := by
  obtain ⟨t,ht⟩ := restrict (exactCube A q) E hθ hρ hm
  let V x := A x ∧ clean E θ (ρ*θ) t x
  refine ⟨V,fun _ hx => hx.1,?_,?_⟩
  · apply le_trans _ (base_to_all A V q (k := d+1) (fun _ h => h.1))
    refine pow_le_pow_left₀ hρ.le (ht.trans (pr_mono ?_)) _
    intro z hz
    exact ⟨hz.1,by simpa only [slot,Gowers.vertex_empty] using hz.1.1 ∅,hz.2⟩
  intro x hx
  apply le_trans _ ((Cube.pr_le _ _).mpr (Cube.clean_pair E θ (ρ*θ) t x hx.2))
  exact pr_mono (fun _ h => ⟨h.1.2,h.2⟩)

#print axioms anchor
end Cyclic.Orders.Agreement.Start
end
