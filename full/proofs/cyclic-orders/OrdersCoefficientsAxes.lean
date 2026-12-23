import OrdersCoefficientsBoxes
import OrdersReturnEnergy

/-! The line hypothesis is hereditary. Every selected derivative has
the required rectangle count even after arbitrary further restriction. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Completion
open Return (Steps Axis)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {k n j d b t : ℕ}

def quad (R : V → Prop) (S : H → Prop) (f : H → V) (q : H × H × H) : Prop :=
  S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1+q.2.1-q.2.2) ∧
    R (f q.1 + f q.2.1 - f q.2.2 - f (q.1+q.2.1-q.2.2))

def rich (n : ℕ) (R : V → Prop) (P : H → Prop) (f : H → V) : Prop :=
  ∀ (l : ℕ), n ≤ l → ∀ S : H → Prop, (∀ t, S t → P t) →
    eps l ≤ pr S → eps (8*l) ≤ pr (quad R S f)

def lines (n : ℕ) (R : V → Prop) (P : Steps k H → Prop) (f : Steps k H → V) : Prop :=
  ∀ i (e : H → Steps k H), Axis e i → rich n R (P ∘ e) (f ∘ e)

theorem lines.mono {P Q : Steps k H → Prop} {f : Steps k H → V} {R T : V → Prop}
    (h : lines n R P f) (hn : n ≤ j) (hs : ∀ x, Q x → P x) (hr : ∀ v, R v → T v) :
    lines j T Q f := by
  intro i e he l hl S hS hp
  exact (h i e he _ (hn.trans hl) S (fun _ h => hs _ (hS _ h)) hp).trans
    (Cube.pr_mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hr _ h.2.2.2.2⟩)

theorem rich_delta (B : Balls V) (P : H → Prop) (f g : H → V)
    (h : ∀ u, P u → eps n ≤ pr (fun x => B.near 1 (g x - g (x+u) - f u))) :
    rich n (B.near 4) P f := by
  intro l hl S hs hp
  let E := fun u x => B.near 1 (g x - g (x+u) - f u)
  let R := fun a u => S (a-u) ∧ E (a-u) u
  have h₀ : eps (l+l) ≤ pr (fun z : H × H => S z.1 ∧ E z.1 z.2) :=
    Return.join S (fun u x => S u ∧ E u x) hp fun u hu =>
      ((eps_le hl).trans (h u (hs u hu))).trans (Cube.pr_mono fun _ hx => ⟨hu,hx⟩)
  have hd : eps (l+l) ≤ pr (fun z : H × H => R z.1 z.2) := by
    rw [Cube.pr_pair_rev R]
    rw [Cube.pr_pair_rev (fun u x => S u ∧ E u x)] at h₀
    exact h₀.trans_eq (Law.avg_congr _ fun u _ =>
      (Cube.pr_shift_sub (fun a => S a ∧ E a u) u).symm)
  rw [show 8*l = 4*(l+l) by omega]
  apply Return.rectangles R _ hd
  rintro a b u v ⟨h₁,e₁⟩ ⟨h₂,e₂⟩ ⟨h₃,e₃⟩ ⟨h₄,e₄⟩
  simp only [quad,show a-u+(b-v)-(b-u)=a-v by abel]
  refine ⟨h₁,h₄,h₂,h₃,?_⟩
  simp only [E,add_sub_cancel] at e₁ e₂ e₃ e₄
  convert B.minus (B.triangle e₂ e₃) (B.triangle e₁ e₄) using 1
  abel

theorem lines_face (B : Balls V) {P : Steps k H → Prop} {f : Steps k H → V} (q : H → V)
    (h : ∀ u, P u → eps n ≤ pr (fun x => B.near 1 (face q univ u x - f u))) :
    lines n (B.near 4) P f := by
  intro i e he
  let J := (univ : Word k).erase i
  apply rich_delta B _ _ (face q J (e 0))
  intro t ht
  apply (h (e t) ht).trans (Cube.pr_mono ?_)
  intro x hx
  have eq (y : H) : face q J (e t) y = face q J (e 0) y :=
    face_congr q (fun j hj => he.2 j (mem_erase.mp hj).1 t) y
  have hi := face_insert q (notMem_erase i univ) (e t) x
  rw [insert_erase (mem_univ i),he.1,eq,eq] at hi
  rw [hi] at hx
  exact hx

omit [Fintype H] in
lemma split_event {P : H → Prop} {q : H → V} {R : V → Prop} {u : Steps k H} {x y : H}
    (h : event P q R (glued (u,x,y))) :
    inside P (u,x) ∧ inside P (u,y) ∧ R (face q univ u x - face q univ u y) := by
  refine ⟨fun w => ?_,fun w => ?_,?_⟩
  · simpa only [slot,glued,raised,Gowers.vertex_cons] using h.1 (raised w)
  · have hi := h.1 (insert 0 (raised w))
    simp only [slot,glued,raised,Gowers.vertex_insert _ _ (Gowers.zero_notMem_succ _),
      Fin.cons_zero,add_sub_cancel,Gowers.vertex_cons] at hi
    exact hi
  · have he := h.2
    simp only [glued] at he
    rw [← face_univ q (Fin.cons (y-x) u) x] at he
    have hu : (univ : Word (k+1)) = insert 0 (raised (univ : Word k)) := by
      rw [Fin.univ_succ,cons_eq_insert]
      rfl
    rw [hu,face_insert _ (show (0 : Fin (k+1)) ∉ raised (univ : Word k) from
      Gowers.zero_notMem_succ _),Fin.cons_zero,add_sub_cancel,raised_face,raised_face] at he
    exact he

theorem atoms {A : H → Prop} {q : H → V} {R : V → Prop} (hn : 1 ≤ n)
    (h : eps n ≤ pr (event (k := k+1) A q R)) :
    ∃ (S : Steps k H → Prop) (f : Steps k H → V), eps (2*n) ≤ pr S ∧
      (∀ u, S u → ∃ y, inside A (u,y) ∧ f u = face q univ u y) ∧
      ∀ u, S u → eps (2*n) ≤ pr (fun x => inside A (u,x) ∧ R (face q univ u x - f u)) := by
  let Q (u : Steps k H) (z : H × H) := event A q R (glued (u,z.1,z.2))
  let S u := eps (2*n) ≤ pr (Q u)
  have hS : eps (2*n) ≤ pr S :=
    Return.many Q hn (h.trans_eq (iso (glueEquiv k H) _).symm)
  have hx (u : Steps k H) : ∃ y, S u → eps (2*n) ≤ pr (fun x => Q u (x,y)) := by
    by_cases ht : S u
    · obtain ⟨y,hy⟩ := Return.freeze (fun x y => Q u (x,y)) ht
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun he => (ht he).elim⟩
  choose y hy using hx
  refine ⟨S,fun u => face q univ u (y u),hS,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx⟩ := Cube.pr_exists ((eps_pos _).trans_le (hy u hu))
    exact ⟨y u,(split_event hx).2.1,rfl⟩
  · intro u hu
    exact (hy u hu).trans (Cube.pr_mono fun _ hx =>
      ⟨(split_event hx).1,(split_event hx).2.2⟩)

#print axioms rich_delta
#print axioms lines_face
#print axioms atoms
end Cyclic.Orders.Coefficients
end
