import OrdersLowerFillSolver

/-! On a symmetric table the two-slot cocycle condition implies the
disjoint interchange identity by two overlapping applications. All
bounds are on the actual arguments at the indicated bit size. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Function
open scoped Classical BigOperators
set_option autoImplicit false
variable {b n N D : ℕ} {V : Type} [AddCommGroup V] {B : Balls V}

abbrev Args (b n : ℕ) := Fin n → L b
abbrev Table (b n : ℕ) (V : Type) := Args b n → V

def push (a : L b) (x : Args b n) : Args b (n+1) := Fin.cons a x

@[simp] lemma push_zero (a : L b) (x : Args b n) : push a x 0 = a := rfl
@[simp] lemma push_succ (a : L b) (x : Args b n) (i : Fin n) : push a x i.succ = x i :=
  Fin.cons_succ _ _ _
@[simp] lemma tail_push (a : L b) (x : Args b n) : Fin.tail (push a x) = x := Fin.tail_cons ..
@[simp] lemma push_tail (x : Args b (n+1)) : push (x 0) (Fin.tail x) = x := Fin.cons_self_tail _
@[simp] lemma update_push_zero (a c : L b) (x : Args b n) :
    update (push a x) 0 c = push c x := Fin.update_cons_zero ..
@[simp] lemma update_push_succ (a c : L b) (x : Args b n) (i : Fin n) :
    update (push a x) i.succ c = push a (update x i c) := (Fin.cons_update ..).symm

lemma Row.tail {x : Args b (n+1)} (hx : Row N x) : Row N (Fin.tail x) :=
  fun i => hx i.succ

def Symmetric (R : Table b n V) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) x, R (x ∘ σ) = R x

def pairAt (R : Table b (n+1) V) (x : Args b n) (i : Fin n) (a c : L b) :=
  R (push a (update x i c))

structure Rule (B : Balls V) (D N : ℕ) (R : Table b (n+1) V) : Prop where
  sym : Symmetric R
  coc : ∀ (x : Args b n) (i : Fin n), Row N x → Assoc B D (Box N) (pairAt R x i)

variable {R : Table b (n+1) V}

omit [AddCommGroup V] in
lemma Symmetric.freeze (hs : Symmetric R) (a : L b) :
    Symmetric (fun x => R (push a x)) := by
  intro σ x
  have he : push a (x ∘ σ) = push a x ∘ σ.viaEmbedding (Fin.succEmb n) := by
    funext j
    cases j using Fin.cases with
    | zero =>
      rw [comp_apply,Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by simp)]
      rfl
    | succ j =>
      change x (σ j) = push a x (σ.viaEmbedding _ (Fin.succEmb n j))
      rw [Equiv.Perm.viaEmbedding_apply]
      exact (push_succ a x (σ j)).symm
  change R (push a (x ∘ σ)) = R (push a x)
  rw [he,hs]

omit [AddCommGroup V] in
lemma Symmetric.pair (hs : Symmetric R) (x : Args b n) (i : Fin n) : Sym (pairAt R x i) := by
  intro a c
  have he : push c (update x i a) ∘ Equiv.swap 0 i.succ = push a (update x i c) := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      by_cases hj : j = i
      · subst j; simp
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
        (show j.succ ≠ i.succ by simpa using hj),hj]
  unfold pairAt
  rw [← he,hs]

omit [AddCommGroup V] in
lemma Symmetric.first {R : Table b (n+2) V} (hs : Symmetric R) (a c : L b) (x : Args b n) :
    R (push a (push c x)) = R (push c (push a x)) := by
  simpa only [pairAt,update_push_zero] using hs.pair (push a x) 0 a c

lemma Rule.freeze {R : Table b (n+2) V} (h : Rule B D N R) {a : L b} (ha : Box N a) :
    Rule B D N (fun x => R (push a x)) := by
  refine ⟨h.sym.freeze a,?_⟩
  intro x i hx
  have he : pairAt (fun y => R (push a y)) x i = pairAt R (push a x) i.succ := by
    funext u v
    rw [pairAt,pairAt,update_push_succ,h.sym.first]
  rw [he]
  exact h.coc _ _ (box_cons ha hx)

lemma assoc_exchange {C : Pair (L b) V} (hs : Sym C) (hc : Assoc B D (Box N) C)
    {a c d : L b} (ha : Box N a) (hc' : Box N c) (hd : Box N d) :
    B.near D (delta (C a) c d - delta (C d) a c) := by
  refine change_near (B.inv (hc a c d ha hc' hd)) ?_
  rw [assoc,delta,delta,hs d (a+c),hs d a,hs d c]
  abel

theorem Rule.interchange {R : Table b (n+2) V} (h : Rule B D N R) (x : Args b n) (i : Fin n)
    (hx : Row N x) {a c u v : L b} (ha : Box N a) (hc : Box N c) (hu : Box N u) (hv : Box N v) :
    B.near (D+D) (delta (fun z => R (push a (push c (update x i z)))) u v -
      delta (fun z => R (push u (push v (update x i z)))) a c) := by
  have e₁ := assoc_exchange (h.sym.pair (push c x) i.succ)
    (h.coc _ _ (box_cons hc hx)) ha hu hv
  have e₂ := assoc_exchange (h.sym.pair (push v x) i.succ)
    (h.coc _ _ (box_cons hv hx)) hc ha hu
  simp only [delta,pairAt,update_push_succ] at e₁ e₂
  have he (z : L b) : R (push v (push c (update x i z))) =
      R (push c (push v (update x i z))) := h.sym.first _ _ _
  simp only [he] at e₁
  simp only [add_comm c a] at e₂
  refine B.join e₁ ?_
  refine change_near e₂ ?_
  unfold delta
  abel

#print axioms Rule.interchange
end Cyclic.Orders.Agreement.Primitive
end
