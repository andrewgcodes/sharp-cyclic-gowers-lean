import OrdersReturn

/-! Reindex every coordinate by its own affine map. The suffix errors
allow arbitrary substitutions, with no enlargement of their tag sets. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered

variable {X : Type}
def substRows (e : Fin s → X → H) (F : Row s H V) : Row s X V :=
  fun z => F (fun j => e j (z j))

omit [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V] in
lemma subst_slice (e : Fin (s+1) → X → H) (F : Row (s+1) H V) (x : X) :
    slice (substRows e F) x = substRows (Fin.tail e) (slice F (e 0 x)) := by
  funext z
  unfold slice substRows
  congr 1
  funext i
  cases i using Fin.cases <;> simp [Fin.tail_def]

omit [AddCommGroup H] [Fintype H] [Module ℚ V] in
lemma subst_error {F : Row s H V} (h : D s l F) (e : Fin s → X → H) :
    D s l (substRows e F) := by
  induction s with
  | zero =>
    rw [D_zero,substRows,Subsingleton.elim (fun j => e j (Fin.elim0 j)) Fin.elim0]
    exact D_zero.mp h
  | succ s ih =>
    obtain ⟨P,hP⟩ := D_succ.mp h
    refine D_succ.mpr ⟨fun i => substRows (Fin.tail e) (P i),fun t => ?_⟩
    obtain ⟨i,hi⟩ := hP (e 0 t)
    exact ⟨i,by rw [subst_slice]; exact ih hi _⟩

omit [Fintype H] [Module ℚ V] in
theorem subst_affine [AddCommGroup X] {F : Row s H V} (h : A s l F)
    (e : Fin s → X → H)
    (he : ∀ i t u, e i t + e i u = e i (t+u) + e i 0) :
    A s (3^s*l) (substRows e F) := by
  induction s with
  | zero => exact A_zero
  | succ s ih =>
    obtain ⟨hs,P,hP,hp⟩ := A_succ.mp h
    have hn : 1 ≤ 3^s := Nat.one_le_pow _ _ (by decide)
    let b := 3^s*l
    have hl : l ≤ b := Nat.le_mul_of_pos_left _ hn
    have hb : 3^(s+1)*l = b+b+b := by unfold b; ring
    have h₁ : l+l ≤ 3^(s+1)*l := by omega
    have htail (i t u) : Fin.tail e i t + Fin.tail e i u =
        Fin.tail e i (t+u) + Fin.tail e i 0 := he i.succ t u
    let Q := fun i => substRows (Fin.tail e) (P i)
    let Z := fun t => substRows (Fin.tail e) (slice F t)
    have hQ (i) : A s b (Q i) := ih (hP i) _ htail
    have hZ (t) : A s b (Z t) := ih (hs t) _ htail
    refine A_succ.mpr ⟨fun t => ?_,fun i => Q (pairDecode h₁ i).1 -
      Q (pairDecode h₁ i).2 + Z (e 0 0),fun i => ?_,fun t u => ?_⟩
    · rw [subst_slice]
      exact (hZ _).mono (by omega)
    · exact (((hQ _).sub (hQ _)).add (hZ _)).mono hb.ge
    obtain ⟨i,hi⟩ := hp (e 0 t) (e 0 u)
    obtain ⟨j,hj⟩ := hp (e 0 (t+u)) (e 0 0)
    obtain ⟨a,ha⟩ := pair_surj h₁ (i,j)
    refine ⟨a,?_⟩
    rw [he 0 t u] at hi
    simp only [ha,subst_slice]
    refine Eq.mp ?_ (((subst_error hi (Fin.tail e)).sub
      (subst_error hj (Fin.tail e))).mono h₁)
    congr 1
    funext z
    simp only [Q,Z,substRows,Pi.sub_apply,Pi.add_apply]
    abel

#print axioms subst_affine
end Cyclic.Orders.Return
end
