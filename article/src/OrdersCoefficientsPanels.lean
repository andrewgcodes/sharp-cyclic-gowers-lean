import OrdersCoefficientsFit
import OrdersCoefficientsOne

/-! Horizontal and vertical lines in a split product. Both the error
predicate and the set of active labels are allowed to grow. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open Return (Steps Axis)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V X Y : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n m l j r d s t C : ℕ}

def panel (n : ℕ) (R : V → Prop) (P : Steps m H → Steps r H → Prop)
    (F : Steps m H → Steps r H → V) :=
  (∀ z, lines n R (fun p => P p z) (fun p => F p z)) ∧ ∀ p, lines n R (P p) (F p)

variable {P Q : Steps m H → Steps r H → Prop} {F : Steps m H → Steps r H → V}
  {R R' : V → Prop}

lemma panel.mono (h : panel n R P F) (hn : n ≤ l) (hs : ∀ x y, Q x y → P x y)
    (hr : ∀ v, R v → R' v) : panel l R' Q F :=
  ⟨fun z => (h.1 z).mono hn (fun p => hs p z) hr,fun p => (h.2 p).mono hn (hs p) hr⟩

lemma panel.flat (h : panel n R P F) :
    lines n R (Function.uncurry P ∘ (Fin.appendEquiv m r).symm)
      (Function.uncurry F ∘ (Fin.appendEquiv m r).symm) := by
  intro i e he
  let a := fun t (j : Fin m) => e t (j.castAdd r)
  let b := fun t (j : Fin r) => e t (j.natAdd m)
  change rich n R (fun t => P (a t) (b t)) (fun t => F (a t) (b t))
  cases i using Fin.addCases with
  | left i =>
    have hb : b = fun _ => b 0 := funext fun t => funext fun j =>
      he.2 (j.natAdd m) (by simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]; omega) t
    rw [hb]
    exact h.1 _ i a ⟨he.1,fun j hj => he.2 _ ((Fin.castAdd_injective m r).ne hj)⟩
  | right i =>
    have ha : a = fun _ => a 0 := funext fun t => funext fun j =>
      he.2 (j.castAdd r) (by simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]; omega) t
    rw [ha]
    exact h.2 _ i b ⟨he.1,fun j hj => he.2 _ ((Fin.natAdd_injective r m).ne hj)⟩

lemma panel.move {P : Steps m H → Steps (r+1) H → Prop}
    {F : Steps m H → Steps (r+1) H → V} (h : panel n R P F) :
    panel n R (fun (p : Steps (m+1) H) z => P (Fin.tail p) (Fin.cons (p 0) z))
      (fun p z => F (Fin.tail p) (Fin.cons (p 0) z)) := by
  refine ⟨?_,fun p => (h.2 (Fin.tail p)).slice (p 0)⟩
  intro z i e he
  cases i using Fin.cases with
  | zero =>
    have ht (t) : Fin.tail (e t) = Fin.tail (e 0) :=
      funext fun j => he.2 j.succ (Fin.succ_ne_zero _) t
    simp only [Function.comp_def,ht,he.1]
    exact (h.2 _).first z
  | succ i =>
    have ht (t) : e t 0 = e 0 0 := he.2 _ (Ne.symm (Fin.succ_ne_zero _)) t
    have ha : Axis (fun t => Fin.tail (e t)) i :=
      ⟨he.1,fun j hj => he.2 j.succ ((Fin.succ_injective m).ne hj)⟩
    simp only [Function.comp_def,ht]
    exact h.1 (Fin.cons (e 0 0) z) i _ ha

omit [AddCommGroup V] in
lemma symbols_in [Fintype X] [Fintype Y] {A : X → Prop} {D : Y → Prop} {f : X → V} {g : Y → V}
    (hs : ∀ x, A x → ∃ y, D y ∧ g y = f x) :
    symbols A f ≤ symbols D g := by
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,he⟩ := hs x (mem_filter.mp hx).2
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,he⟩

omit [AddCommGroup V] in
lemma source_in {A : X → Prop} {D : Y → Prop} {f : X → V} {g : Y → V} {U : Fin d → V}
    {x : V} (hs : ∀ x, A x → ∃ y, D y ∧ g y = f x)
    (hx : source A f U x) : source D g U x := by
  rcases hx with ⟨z,hz,rfl⟩|h
  · exact Or.inl (hs z hz)
  · exact Or.inr h

theorem panel.capture [Module ℚ V] {B : Balls V} {W : Fin d → V}
    (hc : CaptureAt s C) (he : m+r = s)
    (hn : 2 ≤ n) (hl : n ≤ l) (hd : d ≤ l) (hB : Short.Lift.Stable B)
    (hs : symbols (Function.uncurry P) (Function.uncurry F) ≤ 2^l)
    (hp : eps n ≤ pr (Function.uncurry P))
    (h : panel n (Thick B t (RBox l W)) P F) :
    ∃ (j : ℕ) (U : Fin j → V), j ≤ l^C ∧
      (∀ i, source (Function.uncurry P) (Function.uncurry F) W (U i)) ∧
      eps (C*n) ≤ pr (fun x : Steps m H × Steps r H =>
        P x.1 x.2 ∧ Thick B (l^C*t) (RBox (l^C) U) (F x.1 x.2)) := by
  subst s
  let e := (Fin.appendEquiv (α := H) m r).symm
  obtain ⟨S,j,U,hS,hpr,hj,hu,hfit⟩ := hc hn hl hd B hB (Function.uncurry P ∘ e)
    (Function.uncurry F ∘ e) W ((Single.symbols_iso e _ _).trans hs)
    (hp.trans_eq (Completion.iso e _).symm) h.flat
  refine ⟨j,U,hj,fun i => Single.source_iso e (hu i),?_⟩
  rw [← Completion.iso e]
  exact hpr.trans (Cube.pr_mono fun x hx => ⟨hS x hx,hfit x hx⟩)

#print axioms panel.capture
end Cyclic.Orders.Coefficients
end
