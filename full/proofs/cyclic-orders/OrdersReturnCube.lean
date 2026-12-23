import OrdersReturnEnergy
import OrdersGoals
import OrdersUniversal

/-! The two independent bases of a cube give a dense graph of popular
face values. The next exact cube instance is over a fixed quotient. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Completion Module
variable {P : H → Prop} {q : H → V}

omit [Module ℚ V] [Fintype H] in
lemma split_cube (h : Steps k H) (x y : H)
    (hx : exactCube P q (glued (h,x,y))) :
    inside P (h,x) ∧ face q univ h x = face q univ h y := by
  constructor
  · intro w
    have hy := hx.1 (raised w)
    simpa only [slot,glued,raised,Gowers.vertex_cons] using hy
  · have he := (face_univ q (Fin.cons (y-x) h) x).trans hx.2
    have hu : (univ : Word (k+1)) = insert 0 (raised (univ : Word k)) := by
      rw [Fin.univ_succ,cons_eq_insert]
      rfl
    rw [hu,face_insert _ (show (0 : Fin (k+1)) ∉ raised (univ : Word k) from Gowers.zero_notMem_succ _),Fin.cons_zero,
      add_sub_cancel,raised_face,raised_face,sub_eq_zero] at he
    exact he

omit [Module ℚ V] in
theorem labels (hn : 2 ≤ n) (h : eps n ≤ pr (exactCube (d:=k+1) P q)) :
    ∃ (S : Steps k H → Prop) (f : Steps k H → V), eps (2*n) ≤ pr S ∧
      Lines (2*n) S f ∧ ∀ t, S t →
      eps (2*n) ≤ pr (fun x => inside P (t,x) ∧ face q univ t x = f t) := by
  let Q (t : Steps k H) (z : H × H) := exactCube P q (glued (t,z.1,z.2))
  let S t := eps (2*n) ≤ pr (Q t)
  have hS : eps (2*n) ≤ pr S :=
    many Q (by omega) (h.trans_eq (iso (glueEquiv k H) _).symm)
  have hx (t : Steps k H) : ∃ y, S t → eps (2*n) ≤ pr (fun x => Q t (x,y)) := by
    by_cases ht : S t
    · obtain ⟨y,hy⟩ := freeze (fun x y => Q t (x,y)) ht
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun he => (ht he).elim⟩
  choose y hy using hx
  let f t := face q univ t (y t)
  have hf (t) (ht : S t) := (hy t ht).trans
    (pr_mono (Q := fun x => inside P (t,x) ∧ face q univ t x = f t)
      fun x hx => split_cube t x (y t) hx)
  exact ⟨S,f,hS,face_lines q (fun t ht =>
    (hf t ht).trans (pr_mono fun _ hx => hx.2.symm)),hf⟩

omit [Fintype H] in
lemma face_quotient (D : Submodule ℚ V) (q : H → V) (t : Steps k H) (x : H)
    (h : face q univ t x ∈ D) :
    alt (fun w => (D.mkQ ∘ q) (slot w (t,x))) = 0 := by
  rw [face_univ] at h
  simp only [alt,Function.comp_apply,← map_zsmul,← map_sum]
  exact (Submodule.Quotient.mk_eq_zero D).mpr h

lemma lower_cube (h : Rank k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H]
      [Fintype H] [AddCommGroup V] [Module ℚ V] (P : H → Prop) (q : H → V),
      eps n ≤ pr (exactCube (d:=k+1) P q) →
      ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ finrank ℚ W ≤ C*n^k ∧
        eps (C*n) ≤ pr (exactCube (d:=k) P (W.mkQ ∘ q)) := by
  obtain ⟨c,_,hc⟩ := h
  refine ⟨c*2^k + (c*2+2),by omega,?_⟩
  intro n hn H V _ _ _ _ P q hd
  obtain ⟨S,f,hS,hf,ht⟩ := labels hn hd
  obtain ⟨W,hW,hr,hw⟩ := hc (by omega) S f hS hf
  refine ⟨W,hW,hr.trans ?_,?_⟩
  · rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hp (t) (hs : S t ∧ f t ∈ W) :
        eps (2*n) ≤ pr (fun x => exactCube P (W.mkQ ∘ q) (t,x)) := by
      refine (ht t hs.1).trans (pr_mono ?_)
      intro x hx
      exact ⟨hx.1, face_quotient W q t x (hx.2.symm ▸ hs.2)⟩
    apply (eps_le (show c*(2*n)+2*n ≤ (c*2^k+(c*2+2))*n by
      rw [← mul_assoc,← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))).trans
    exact join _ (fun t x => exactCube P (W.mkQ ∘ q) (t,x)) hw hp

theorem cube_step (h : Rank k) (ih : Goal.ExactSparse k) : Goal.ExactSparse (k+1) := by
  obtain ⟨c,hc,h⟩ := lower_cube h
  obtain ⟨b,_,ih⟩ := ih
  let C := b*c + (b*c^(k-1) + c)
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn H V _ _ _ _ P q hd
  obtain ⟨W,hW,hr,hp⟩ := h hn P q hd
  obtain ⟨S,hS,hs,hq⟩ := ih (hn.trans (Nat.le_mul_of_pos_left _ hc)) P (W.mkQ ∘ q) hp
  obtain ⟨Y,hY,hy,hmem⟩ := hq.lift
  refine ⟨S,hS,(eps_le ?_).trans hs,Y,hY,hy.trans ?_,hmem⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [Nat.add_sub_cancel,mul_pow,← mul_assoc]
    refine (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < n)
        (Nat.sub_le k 1))) hr).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem cube_zero : Goal.ExactSparse 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n hn H V _ _ _ _ P q hd
  let S x := P x ∧ q x = 0
  refine ⟨S,fun _ hx => hx.1,?_,⊥,inferInstance,by simp,fun _ hx => hx.2⟩
  rw [one_mul,← show pr (fun z : Params 0 H => S z.2) = pr S by
    rw [pr_pair (fun (_ : Steps 0 H) x => S x),Law.avg_const]]
  apply hd.trans (pr_mono ?_)
  rintro ⟨t,x⟩ ⟨hp,hq⟩
  refine ⟨by simpa [slot,Gowers.vertex] using hp ∅,?_⟩
  have hsum : (univ : Finset (Word 0)) = {∅} :=
    Finset.ext fun w => by rw [mem_singleton]; exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
  rw [alt,hsum,sum_singleton,card_empty,pow_zero,one_smul] at hq
  simpa [slot,Gowers.vertex] using hq

theorem exact_of_rank (h : ∀ s, Rank s) (k : ℕ) : Goal.ExactSparse k := by
  induction k with
  | zero => exact cube_zero
  | succ k ih => exact cube_step (h k) ih

#print axioms labels
#print axioms exact_of_rank
end Cyclic.Orders.Return
end
