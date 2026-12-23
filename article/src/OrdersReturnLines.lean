import OrdersReturnProb
import OrdersOrderedDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A line condition stable on restricting the domain. It applies both
to partial Freiman functions and to popular values of cube differences. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered
abbrev Steps (s : ℕ) (H : Type) := Fin s → H

def Quad (S : H → Prop) (f : H → V) (q : H × H × H) : Prop :=
  S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1+q.2.1-q.2.2) ∧
    f q.1 + f q.2.1 = f q.2.2 + f (q.1+q.2.1-q.2.2)

def Rich (n : ℕ) (P : H → Prop) (f : H → V) : Prop :=
  ∀ (l : ℕ), n ≤ l → ∀ S : H → Prop, (∀ t, S t → P t) →
    eps l ≤ pr S → eps (8*l) ≤ pr (Quad S f)

def Axis (e : H → Steps s H) (i : Fin s) : Prop :=
  (∀ t, e t i = t) ∧ ∀ j, j ≠ i → ∀ t, e t j = e 0 j

def Lines (n : ℕ) (P : Steps s H → Prop) (f : Steps s H → V) : Prop :=
  ∀ i (e : H → Steps s H), Axis e i → Rich n (P ∘ e) (f ∘ e)

def Both (n : ℕ) (P : Steps m H → Steps r H → Prop) (f : Steps m H → Steps r H → V) :=
  (∀ z, Lines n (fun p => P p z) (fun p => f p z)) ∧ ∀ p, Lines n (P p) (f p)

variable {P Q : Steps s H → Prop} {f : Steps s H → V}
  {U : Steps m H → Steps r H → Prop} {F : Steps m H → Steps r H → V}

omit [Module ℚ V] in
lemma Lines.restrict (h : Lines n P f) (hl : n ≤ l) (hQ : ∀ x, Q x → P x) :
    Lines l Q f := by
  intro i e he t ht S hs
  exact h i e he t (hl.trans ht) S (fun a ha => hQ _ (hs a ha))

omit [Module ℚ V] in
lemma Both.restrict {T : Steps m H → Steps r H → Prop}
    (h : Both n U F) (hl : n ≤ l) (hQ : ∀ p z, T p z → U p z) : Both l T F :=
  ⟨fun z => (h.1 z).restrict hl (fun p => hQ p z),
    fun p => (h.2 p).restrict hl (hQ p)⟩

omit [Module ℚ V] [Fintype H] [AddCommGroup V] in
lemma Axis.cons {e : H → Steps r H} {i : Fin r} (h : Axis e i) (t : H) :
    Axis (fun x => Fin.cons t (e x)) i.succ := by
  constructor
  · intro x
    simp only [Fin.cons_succ,h.1]
  · intro j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      intro hj x
      simpa only [Fin.cons_succ] using h.2 j (fun hji => hj (hji ▸ rfl)) x

omit [Module ℚ V] in
lemma Lines.slice {P : Steps (s+1) H → Prop} {f : Steps (s+1) H → V}
    (h : Lines n P f) (t : H) : Lines n (slice P t) (slice f t) :=
  fun _ _ he => h _ _ (he.cons t)

omit [Module ℚ V] in
lemma Lines.first {P : Steps (s+1) H → Prop} {f : Steps (s+1) H → V}
    (h : Lines n P f) (z : Steps s H) :
    Rich n (fun t => P (Fin.cons t z)) (fun t => f (Fin.cons t z)) := by
  apply h 0 (fun t => Fin.cons t z)
  refine ⟨fun t => Fin.cons_zero _ _,?_⟩
  intro j
  cases j using Fin.cases <;> simp

omit [Module ℚ V] in
lemma Both.flat (h : Both n U F) :
    Lines n (fun x => Function.uncurry U ((Fin.appendEquiv m r).symm x))
      (fun x => Function.uncurry F ((Fin.appendEquiv m r).symm x)) := by
  intro i e
  let a := fun t (j : Fin m) => e t (j.castAdd r)
  let b := fun t (j : Fin r) => e t (j.natAdd m)
  change Axis e i → Rich n (fun t => U (a t) (b t)) (fun t => F (a t) (b t))
  cases i using Fin.addCases with
  | left i =>
    intro he
    have hb : ∀ t, b t = b 0 := fun t => funext fun j => he.2 (j.natAdd m) (by simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]; omega) t
    have ha : Axis a i := ⟨he.1,fun j hj => he.2 (j.castAdd r) ((Fin.castAdd_injective m r).ne hj)⟩
    have beq : b = fun _ => b 0 := funext hb
    rw [beq]
    exact h.1 (b 0) i a ha
  | right i =>
    intro he
    have ha : ∀ t, a t = a 0 := fun t => funext fun j => he.2 (j.castAdd r) (by simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]; omega) t
    have hb : Axis b i := ⟨he.1,fun j hj => he.2 (j.natAdd m) ((Fin.natAdd_injective r m).ne hj)⟩
    have aeq : a = fun _ => a 0 := funext ha
    rw [aeq]
    exact h.2 (a 0) i b hb

omit [Module ℚ V] in
lemma Both.move {U : Steps m H → Steps (r+1) H → Prop}
    {F : Steps m H → Steps (r+1) H → V} (h : Both n U F) :
    Both n (fun (p : Steps (m+1) H) z => U (Fin.tail p) (Fin.cons (p 0) z))
      (fun p z => F (Fin.tail p) (Fin.cons (p 0) z)) := by
  refine ⟨?_,fun p => (h.2 (Fin.tail p)).slice (p 0)⟩
  intro z i e
  cases i using Fin.cases with
  | zero =>
    intro he
    have ht (t) : Fin.tail (e t) = Fin.tail (e 0) :=
      funext fun j => he.2 j.succ (Fin.succ_ne_zero _) t
    simp only [Function.comp_def,ht,he.1]
    exact (h.2 _).first z
  | succ i =>
    intro he
    have ht (t) : e t 0 = e 0 0 := he.2 _ (Ne.symm (Fin.succ_ne_zero _)) t
    have ha : Axis (fun t => Fin.tail (e t)) i :=
      ⟨he.1,fun j hj => he.2 j.succ ((Fin.succ_injective m).ne hj)⟩
    simp only [Function.comp_def,ht]
    exact h.1 (Fin.cons (e 0 0) z) i _ ha

def RankAt (s C : ℕ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
    [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (P : Steps s H → Prop) (f : Steps s H → V),
    eps n ≤ pr P → Lines n P f →
      ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ C*n^s ∧
        eps (C*n) ≤ pr (fun x => P x ∧ f x ∈ W)

def Rank (s : ℕ) := ∃ C, 1 ≤ C ∧ RankAt s C

#print axioms Both.move
#print axioms Both.flat
end Cyclic.Orders.Return
end
