import OrdersOrderedGraph
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Counting Cube

def glue (F : H → Row r H V) : Row (r+1) H V :=
  fun p => F (p 0) (Fin.tail p)

theorem slice_glue (F : H → Row r H V) (t : H) : slice (glue F) t = F t := by
  funext p
  simp [slice,glue]

def extendCost : ℕ := 600
def mixedCost : ℕ := 600*4

variable [AddCommGroup H] [Fintype H] [AddCommGroup V]
  {R T : ℕ → V → Prop}

theorem Bounds.episodes (b : Bounds T) (S : H → Prop) (F : H → V)
    (h : eps l ≤ pr (fun q : H × H × H =>
      S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1+q.2.1-q.2.2) ∧
      T l (F q.1+F q.2.1-F q.2.2-F (q.1+q.2.1-q.2.2)))) :
    eps l * size H ^ 3 ≤ num ((b.balls l).inQuad S F) := by
  rw [le_pr, size_prod, size_prod, ← pow_two, ← pow_succ'] at h
  refine h.trans (num_inj (fun z => ((z.1,z.2.2),(z.1+z.2.1-z.2.2,z.2.1))) ?_ ?_)
  · rintro ⟨a,u,v⟩ ⟨ha,hu,hv,hw,he⟩
    refine ⟨ha,hv,hw,hu,by dsimp; abel,?_⟩
    change T (1*l) ((F a - F v) - (F (a+u-v) - F u))
    rw [one_mul]
    convert he using 1
    abel
  · rintro ⟨a,u,v⟩ ⟨b,x,y⟩ _ _ he
    simp only [Prod.mk.injEq] at he
    rw [he.1.1,he.1.2,he.2.2]

theorem Bounds.extend (b : Bounds R) (e : Bounds T)
    (hl : 1 ≤ l) (S : H → Prop) (F : H → V) (hF : ∀ t, S t → R l (F t))
    (h : eps l * size H ^ 3 ≤ num ((e.balls l).inQuad S F)) :
    ∃ G : H → V, (∀ t, R (extendCost*l) (G t)) ∧
      (∃ P : Ordered.Idx (extendCost*l) → V, (∀ i, R (extendCost*l) (P i)) ∧
        ∀ t u, ∃ i, T (extendCost*l) (G t + G u - G (t+u) - P i)) ∧
      eps (extendCost*l) ≤ pr (fun t => S t ∧ G t = F t) ∧
      ∀ t, ∃ p q a, S p ∧ S q ∧ S a ∧ G t = F p - F q + F a := by
  obtain ⟨G,hg,ha,L,hL⟩ := Graph.model _ S F hl h
  have hsmall (t) : R (l+l+l) (G t) := by
    obtain ⟨p,q,a,hp,hq,ha,he⟩ := hg t
    rw [he]
    exact b.add (b.sub (hF _ hp) (hF _ hq)) (hF _ ha)
  refine ⟨G,fun t => b.mono (hsmall t) (by unfold extendCost; omega),
    ⟨fun i => defect G (L i).1 (L i).2,fun _ => b.mono
      (b.sub (b.add (hsmall _) (hsmall _)) (hsmall _)) (by unfold extendCost; omega),?_⟩,
    (eps_le (by unfold extendCost; omega)).trans ha,hg⟩
  intro t u
  obtain ⟨i,hi⟩ := hL t u
  exact ⟨i,e.mono (a := 416*l) hi (by unfold extendCost; omega)⟩

theorem A.extend (hl : 1 ≤ l) (S : H → Prop) (F : H → Row r H V)
    (hF : ∀ t, S t → A r l (F t))
    (h : eps l ≤ pr (fun q : H × H × H =>
      S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1+q.2.1-q.2.2) ∧
      D r l (F q.1+F q.2.1-F q.2.2-F (q.1+q.2.1-q.2.2)))) :
    ∃ G : Row (r+1) H V, A (r+1) (extendCost*l) G ∧
      eps (extendCost*l) ≤ pr (fun t => S t ∧ Ordered.slice G t = F t) := by
  obtain ⟨G,hg,hp,ha,_⟩ := abounds.extend dbounds hl S F hF (dbounds.episodes S F h)
  exact ⟨glue G,A_succ.mpr (by simp only [slice_glue];exact ⟨hg,hp⟩),
    by simp only [slice_glue];exact ha⟩

theorem B.extend (hl : 1 ≤ l) (S : H → Prop) (F : H → Tab m r H V)
    (hF : ∀ t, S t → B m r l (F t))
    (h : eps l ≤ pr (fun q : H × H × H =>
      S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1+q.2.1-q.2.2) ∧
      E m r l (F q.1+F q.2.1-F q.2.2-F (q.1+q.2.1-q.2.2)))) :
    ∃ G : Tab (m+1) r H V, B (m+1) r (extendCost*l) G ∧
      eps (extendCost*l) ≤ pr (fun t => S t ∧ Ordered.slice G t = F t) := by
  obtain ⟨G,hg,hp,ha,_⟩ := bbounds.extend ebounds hl S F hF (ebounds.episodes S F h)
  exact ⟨glue G,B_succ.mpr (by simp only [slice_glue];exact ⟨hg,hp⟩),
    by simp only [slice_glue];exact ha⟩

theorem A.mixed [Module ℚ V] (hl : 1 ≤ l) (s : H) (S : H → Prop) (F F' F'' : H → Row r H V)
    (hF : ∀ t, S t → A r l (F t))
    (h : eps l ≤ pr (fun q : H × H => S q.1 ∧ D r l (F q.1 + F' q.2 + F'' (s-q.1-q.2)))) :
    ∃ G : Row (r+1) H V, A (r+1) (mixedCost*l) G ∧
      eps (mixedCost*l) ≤ pr (fun t => S t ∧ Ordered.slice G t = F t) ∧
      ∀ a, Ordered.slice G a ∈ Submodule.span ℚ (F '' {t | S t}) := by
  rw [le_pr,size_prod,← pow_two] at h
  have he := (dbounds.balls l).mixed_count S F F' F'' s _ _ (eps_pos l) h (by
    intro i j hij
    exact ⟨hij.1,show D r (1*l) _ from by rw [one_mul]; exact hij.2⟩)
  have hh : eps (4*l) * size H ^ 3 ≤ num ((dbounds.balls (4*l)).inQuad S F) := by
    rw [Nat.mul_comm 4 l, eps_pow]
    refine he.trans (num_mono ?_)
    intro z hz
    refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,?_⟩
    have h' := hz.2.2.2.2.2
    simp only [Balls.scaled,Bounds.balls,mul_one,one_mul,Nat.mul_comm l 4] at h' ⊢
    exact h'
  obtain ⟨G,hg,hp,ha,hw⟩ := abounds.extend dbounds (l := 4*l) (by omega) S F
    (fun t ht => (hF _ ht).mono (by omega)) hh
  rw [show mixedCost*l = extendCost*(4*l) by unfold mixedCost extendCost;ring]
  refine ⟨glue G,A_succ.mpr (by simp only [slice_glue];exact ⟨hg,hp⟩),
    by simp only [slice_glue];exact ha,fun t => ?_⟩
  obtain ⟨p,q,a,hp,hq,ha,he⟩ := hw t
  rw [slice_glue,he]
  have hs (i) (hi : S i) : F i ∈ Submodule.span ℚ (F '' {t | S t}) :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  exact Submodule.add_mem _ (Submodule.sub_mem _ (hs _ hp) (hs _ hq)) (hs _ ha)
end Cyclic.Orders.Ordered
end
