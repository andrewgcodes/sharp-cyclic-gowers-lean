import OrdersPeel
import OrdersGowersCollision

/-! Dyadic conditional density estimates used in peeling tags. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

lemma eps_add (n l : ℕ) : eps (n+l) = eps n * eps l := by
  rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]

lemma twice (hn : 1 ≤ n) : eps (2*n) ≤ eps n / 2 := by
  refine (eps_le (show n+1 ≤ 2*n by omega)).trans_eq ?_
  rw [eps_add,show eps 1 = (1:ℝ)/2 by simp [eps],mul_one_div]

lemma heavy (f : X → ℝ) (hf : ∀ x, f x ≤ 1) (hn : 1 ≤ n)
    (h : eps n ≤ (Law.unif X).avg f) :
    eps (2*n) ≤ pr (fun x => eps (2*n) ≤ f x) := by
  have hb : (Law.unif X).avg f ≤ pr (fun x => eps (2*n) ≤ f x) + eps (2*n) := by
    rw [pr,Law.probability,← Law.avg_const (Law.unif X) (eps (2*n))]
    simp only [Law.avg_const]
    have h' := (Law.unif X).avg_add (fun x => if eps (2*n) ≤ f x then 1 else 0)
      (fun _ => eps (2*n))
    rw [Law.avg_const] at h'
    rw [← h']
    refine Law.avg_mono _ (fun x _ => ?_)
    split
    · exact (hf _).trans (le_add_of_nonneg_right (eps_pos _).le)
    · next hx => simpa using (le_of_not_ge hx)
  linarith only [h,hb,twice hn]

lemma many (P : X → Y → Prop) (hn : 1 ≤ n)
    (h : eps n ≤ pr (fun z : X × Y => P z.1 z.2)) :
    eps (2*n) ≤ pr (fun x => eps (2*n) ≤ pr (P x)) := by
  rw [pr_pair P] at h
  exact heavy _ (fun x => (pr_range _).2) hn h

lemma join (U : X → Prop) (P : X → Y → Prop) (hu : eps n ≤ pr U)
    (h : ∀ x, U x → eps l ≤ pr (P x)) :
    eps (n+l) ≤ pr (fun z : X × Y => P z.1 z.2) := by
  rw [eps_add]
  exact (mul_le_mul_of_nonneg_right hu (eps_pos _).le).trans (pr_partial U P h)

lemma freeze (P : X → Y → Prop) (h : eps n ≤ pr (fun z : X × Y => P z.1 z.2)) :
    ∃ y, eps n ≤ pr (fun x => P x y) := by
  rw [pr_pair_rev P] at h
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => pr (fun x => P x y)) univ_nonempty
  exact ⟨y,h.trans (Law.avg_of_le _ fun x _ => hy x (mem_univ x))⟩

lemma pigeon (P : X → Prop) (i : X → Fin (2^l)) (h : eps n ≤ pr P) :
    ∃ v, eps (n+l) ≤ pr (fun x => P x ∧ i x = v) := by
  let Q v x := P x ∧ i x = v
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v => pr (Q v)) univ_nonempty
  have hh : eps n ≤ Counting.size (Fin (2^l)) * pr (Q v) :=
    (h.trans (pr_mono (Q := fun x => ∃ v, Q v x) fun x hx => ⟨_,hx,rfl⟩)).trans
      (pr_union_bound (P := Q) (fun a => hv a (mem_univ a)))
  simp only [Counting.size,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hh
  refine ⟨v,?_⟩
  rw [eps_add,show eps l = (1:ℝ)/2^l from rfl,mul_one_div,div_le_iff₀ (by positivity),mul_comm]
  exact hh

lemma collide (P : X → Y → Prop) (i : X → Y → Fin (2^l))
    (h : eps n ≤ pr (fun z : X × Y => P z.1 z.2)) :
    ∃ y, eps (2*(n+l)) ≤ pr (fun z : X × Y =>
      P z.1 z.2 ∧ P z.1 y ∧ i z.1 z.2 = i z.1 y) := by
  obtain ⟨v,hv⟩ := pigeon _ (fun z : X × Y => i z.1 z.2) h
  apply freeze (fun (z : X × Y) y => P z.1 z.2 ∧ P z.1 y ∧ i z.1 z.2 = i z.1 y)
  rw [Nat.mul_comm 2,eps_pow,← Completion.iso (Equiv.prodAssoc X Y Y).symm]
  refine ((pow_le_pow_left₀ (eps_pos _).le hv 2).trans
    (Completion.collide (fun x y => P x y ∧ i x y = v))).trans (pr_mono ?_)
  exact fun z hz => ⟨hz.1.1,hz.2.1,hz.1.2.trans hz.2.2.symm⟩

#print axioms collide
end Cyclic.Orders.Return
end
