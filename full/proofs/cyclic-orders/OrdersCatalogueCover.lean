import OrdersBracketNearFourAverage

/-! Cover all but a prescribed fraction of rows by a deterministic
list of columns. Each extra column is chosen on the uncovered rows. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [Nonempty I] {B J : ℕ} {δ : ℝ}
variable [Nonempty H]

def miss (D : I → Prop) (P : I → H → Prop) (s : Fin J → H) (i : I) :=
  D i ∧ ∀ j, ¬ P i (s j)

lemma gain (D : I → Prop) (P : I → H → Prop)
    (h : ∀ i, D i → δ ≤ pr (P i)) :
    ∃ x, pr D * δ ≤ pr (fun i => D i ∧ P i x) := by
  let E := fun i x => D i ∧ P i x
  have hh := Cube.pr_partial D E (b:=δ) (fun i hi =>
    (h i hi).trans (Cube.pr_mono fun _ he => ⟨hi,he⟩))
  rw [Cube.pr_pair_rev] at hh
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => pr (fun i => E i x)) univ_nonempty
  exact ⟨x,hh.trans (Law.avg_of_le _ (fun j _ => hx j (mem_univ _)))⟩

lemma remove (D P : I → Prop) : pr (fun i => D i ∧ ¬P i) + pr (fun i => D i ∧ P i) =
    pr D := by
  rw [Cube.pr_num,Cube.pr_num,Cube.pr_num,← add_div,add_comm,Counting.num_split D P]

theorem cover (D : I → Prop) (P : I → H → Prop) (h : ∀ i, D i → δ ≤ pr (P i))
    (hd : 0 ≤ δ) (J : ℕ) :
    ∃ s : Fin J → H, (1+J*δ)*pr (miss D P s) ≤ pr D := by
  induction J with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp
    exact Cube.pr_mono fun _ hi => hi.1
  | succ J ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨x,hx⟩ := gain (miss D P s) P (fun i hi => h i hi.1)
    refine ⟨Fin.cons x s,?_⟩
    have hl : pr (miss D P (Fin.cons x s)) ≤ pr (fun i => miss D P s i ∧ ¬P i x) := by
      refine Cube.pr_mono fun i hi => ⟨⟨hi.1,fun j => ?_⟩,?_⟩
      · simpa using hi.2 (Fin.succ j)
      simpa using hi.2 0
    have ht := remove (miss D P s) (fun i => P i x)
    have hn := (Cube.pr_range (fun i => miss D P s i ∧ P i x)).1
    have hm := mul_le_mul_of_nonneg_left (show pr (miss D P (Fin.cons x s)) ≤
        pr (miss D P s) by linarith only [hl,ht,hn]) (show (J:ℝ)*δ ≥ 0 by positivity)
    have hd' := mul_le_mul_of_nonneg_left (show pr (miss D P (Fin.cons x s)) ≤
        pr (miss D P s) by linarith only [hl,ht,hn]) hd
    rw [Nat.cast_succ]
    nlinarith only [hm,hd',hs,hx,hl,ht,hn]

#print axioms cover
end Cyclic.Orders.Joint.Catalogue
end
