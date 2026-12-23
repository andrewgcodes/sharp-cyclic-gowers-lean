import OrdersCatalogueHits

/-! Choose the catalogues first, independently for each direction.
No choice uses the values of the map whose slopes will be fitted.
In particular the order of an offered difference is independent
of the prescribed failure probability. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [Nonempty I] {B J : ℕ} {δ : ℝ}
variable [AddCommGroup H]

structure Pair (H : Type) (B : ℕ) where
  x : H
  m : ℕ
  pos : 1 ≤ m
  bound : m ≤ B+1

def Pair.stop (q : Pair H B) (t : H) := q.x + q.m • t
def Pair.active (q : Pair H B) (t : H) (P : H → Prop) :=
  P q.x ∧ P (q.stop t)

abbrev Index (B J : ℕ) := Fin J × Fin (B+1) × Fin (B+1)

def offer (t : H) (s : Fin J → H) (i : Index B J) : Pair H B :=
  ⟨s i.1+i.2.1.val • t,max 1 (i.2.2.val-i.2.1.val),by omega,by omega⟩

omit [Fintype H] in
theorem found (t : H) (P : H → Prop) (s : Fin J → H) (r : Fin J)
    (h : hits P (fun i : Fin (B+1) => i.val • t) (s r)) :
    ∃ i : Index B J, (offer t s i).active t P := by
  obtain ⟨i,j,he,hx,hy⟩ := h
  refine ⟨(r,i,j),hx,?_⟩
  change P (s r + i.val • t + (max 1 (j.val-i.val)) • t)
  have hh : i.val < j.val := he
  rwa [add_assoc,← add_smul,show i.val + max 1 (j.val-i.val) = j.val by omega]

theorem catalogue (D : I → Prop) (P : I → H → Prop) (T : Type) (t : T → H)
    (h : ∀ i, D i → 2*rate B ≤ pr (P i)) (J : ℕ) :
    ∃ c : T → Index B J → Pair H B, ∀ a,
      pr (fun i => D i ∧ ∀ j, ¬ (c a j).active (t a) (P i)) ≤ 1/(1+J*rate B) := by
  let f := fun a (i : Fin (B+1)) => i.val • t a
  have hr : 0 < rate B := by unfold rate;positivity
  choose s hs using fun a => cover D (fun i => hits (P i) (f a))
    (fun i hi => frequent _ _ (h i hi)) hr.le J
  refine ⟨fun a => offer (t a) (s a),fun a => ?_⟩
  apply le_trans _ ((le_div_iff₀ (by positivity : 0 < 1+(J:ℝ)*rate B)).mpr
    ((mul_comm _ _).le.trans ((hs a).trans (Cube.pr_range _).2)))
  refine Cube.pr_mono fun i hi => ⟨hi.1,?_⟩
  intro r hh
  obtain ⟨j,hj⟩ := found (t a) _ _ r hh
  exact hi.2 j hj

#print axioms catalogue
end Cyclic.Orders.Joint.Catalogue
end
