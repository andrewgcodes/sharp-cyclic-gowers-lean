import OrdersOrderedBasic
import OrdersPeel
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Counting Cube
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem eps_add' (a b : ℕ) : eps (a+b) = eps a * eps b := by
  rw [eps, eps, eps, pow_add, div_mul_div_comm, one_mul]

theorem pr_bij (e : X ≃ Y) (P : Y → Prop) : pr (fun x => P (e x)) = pr P := by
  simp only [pr_num,size,Fintype.card_congr e,num_sum,e.sum_comp (fun y => if P y then (1:ℝ) else 0)]

theorem pr_cons [Fintype H] [Nonempty H] (P : (Fin (m+1) → H) → Prop) :
    pr (fun z : H × (Fin m → H) => P (Fin.cons z.1 z.2)) = pr P :=
  pr_bij (Fin.consEquiv (fun _ => H)) P

theorem pr_cons_pair [Fintype H] [Nonempty H] (P : ((Fin (m+1) → H) × Y) → Prop) :
    pr (fun z : H × (Fin m → H) × Y => P (Fin.cons z.1 z.2.1,z.2.2)) = pr P :=
  pr_bij ((Equiv.prodAssoc ..).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ => H)) (Equiv.refl Y))) P

theorem pr_fst (P : X × Y → Prop) :
    pr P = (Law.unif X).avg (fun x => pr (fun y => P (x,y))) :=
  pr_pair (fun x y => P (x,y))

theorem pr_snd (P : X × Y → Prop) :
    pr P = (Law.unif Y).avg (fun y => pr (fun x => P (x,y))) :=
  pr_pair_rev (fun x y => P (x,y))

theorem choose_fibre {δ : ℝ} {P : X × Y → Prop} (hp : δ ≤ pr P) :
    ∃ x, δ ≤ pr (fun y => P (x,y)) := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => pr (fun y => P (x,y))) univ_nonempty
  rw [pr_fst] at hp
  exact ⟨x,hp.trans (Law.avg_of_le _ (fun z _ => hx z (mem_univ _)))⟩

theorem prune_fibre {P : X × Y → Prop} (hp : eps l ≤ pr P) :
    eps (l+1) ≤ pr (fun x => eps (l+1) ≤ pr (fun y => P (x,y))) := by
  let Q := fun x => eps (l+1) ≤ pr (fun y => P (x,y))
  have hv : pr P ≤ pr Q + eps (l+1) := by
    rw [pr_fst,pr,Law.probability,← (Law.unif X).avg_const (eps (l+1)),← Law.avg_add]
    apply Law.avg_mono
    intro x _
    split
    · exact (pr_range _).2.trans (le_add_of_nonneg_right (eps_pos _).le)
    · rename_i hx
      exact (not_le.mp hx).le.trans (le_add_of_nonneg_left le_rfl)
  have hh : eps (l+1) = eps l / 2 := by rw [eps_add', show eps 1 = 1 / (2:ℝ) ^ 1 from rfl]; ring
  change _ ≤ pr Q
  linarith

theorem prune_both {P : X × Y → Prop} (hl : 1 ≤ l) (hp : eps l ≤ pr P) :
    eps (2*l) ≤ pr (fun x => eps (2*l) ≤ pr (fun y => P (x,y))) :=
  (eps_le (by omega : l+1 ≤ 2*l)).trans ((prune_fibre hp).trans
    (pr_mono fun _ hx => (eps_le (by omega : l+1 ≤ 2*l)).trans hx))

theorem freeze_tag (k : X → Ordered.Idx j) {P : X → Prop} (hp : eps l ≤ pr P) :
    ∃ i, eps (l+j) ≤ pr (fun x => k x = i ∧ P x) := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Ordered.Idx j))
    (fun i => pr (fun x => k x = i ∧ P x)) univ_nonempty
  have h := pr_union_bound (P := fun i x => k x = i ∧ P x) (fun a => hi a (mem_univ _))
  simp only [Ordered.Idx, size, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  have he := hp.trans ((pr_mono (fun x hx => ⟨k x,rfl,hx⟩ :
    ∀ x, P x → ∃ i, k x = i ∧ P x)).trans h)
  refine ⟨i,?_⟩
  rw [eps_add', show eps j = 1 / (2:ℝ)^j from rfl,mul_one_div, div_le_iff₀ (by positivity),mul_comm]
  exact he

theorem pr_collide {P : X × Y → Prop} (hp : eps l ≤ pr P) :
    eps (2*l) ≤ pr (fun z : X × Y × Y => P (z.1,z.2.1) ∧ P (z.1,z.2.2)) := by
  rw [Nat.mul_comm, eps_pow, pr_fst]
  rw [pr_fst] at hp
  apply (pow_le_pow_left₀ (eps_pos _).le hp 2).trans
  apply (Law.avg_sq _ _).trans
  apply Law.avg_mono
  intro i _
  simp only [pr_num, size_prod, num_prod (fun y => P (i,y)) (fun y => P (i,y)), pow_two,
    div_mul_div_comm]
  exact le_rfl

theorem collide_tag (k : X → Ordered.Idx l) {P : X × Y → Prop}
    (hl : 1 ≤ l) (hp : eps l ≤ pr P) :
    ∃ a : X, eps (8*l) ≤ pr (fun b => k b = k a ∧
      eps (8*l) ≤ pr (fun y => P (b,y) ∧ P (a,y))) := by
  obtain ⟨i,hi⟩ := freeze_tag (fun z : X × Y => k z.1) hp
  let R := fun z : Y × X => k z.2 = i ∧ P (z.2,z.1)
  have hr : eps (l+l) ≤ pr R := (pr_bij (Equiv.prodComm Y X)
    (fun z : X × Y => k z.1 = i ∧ P z)).symm ▸ hi
  have hc := pr_collide hr
  let Q := fun z : X × X × Y => R (z.2.2,z.1) ∧ R (z.2.2,z.2.1)
  have hq : eps (2*(l+l)) ≤ pr Q := by
    let e : X × X × Y ≃ Y × X × X := (Equiv.prodAssoc X X Y).symm.trans (Equiv.prodComm _ _)
    exact hc.trans (pr_bij e (fun z => R (z.1,z.2.1) ∧ R (z.1,z.2.2))).ge
  obtain ⟨a,ha⟩ := choose_fibre hq
  refine ⟨a, (eps_le (by omega : 2*(2*(l+l)) ≤ 8*l)).trans
    ((prune_both (by omega) ha).trans (pr_mono ?_))⟩
  intro b hb
  obtain ⟨y,hy⟩ := pr_exists ((eps_pos _).trans_le hb)
  refine ⟨hy.2.1.trans hy.1.1.symm,(eps_le (by omega : 2*(2*(l+l)) ≤ 8*l)).trans ?_⟩
  exact hb.trans (pr_mono fun _ h => ⟨h.2.2,h.1.2⟩)

end Cyclic.Orders.Ordered
end
