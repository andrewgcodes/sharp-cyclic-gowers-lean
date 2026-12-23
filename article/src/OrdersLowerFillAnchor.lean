import OrdersLowerFillDescend

/-! Restrict the cochain to cubes based at zero. The two splits
through a common intermediate base give the cocycle identity.
After symmetrization the identities cost at most a factorial in
the fixed arity. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Function Moments
open scoped Classical BigOperators
set_option autoImplicit false
variable {b n N D : ℕ} {V : Type} [AddCommGroup V] {B : Balls V}

abbrev Cochain (b n : ℕ) (V : Type) := Params n (L b) → V
def AllSplit (B : Balls V) (D : ℕ) (R : Cochain b n V) :=
  ∀ i c y, B.near D (R (grow i c y) - R c - R (tail i c y))
def AllPerm (B : Balls V) (D : ℕ) (R : Cochain b n V) :=
  ∀ (σ : Perm n) c, B.near D (R (c.1 ∘ σ,c.2) - R c)

def start (R : Cochain b n V) : Table b n V := fun x => R (x,0)

lemma AllSplit.set {R : Cochain b n V} (h : AllSplit B D R) (i : Fin n)
    (x : Args b n) (a c : L b) :
    B.near D (start R (update x i (a+c)) - start R (update x i a) - R (update x i c,a)) := by
  have he : update x i a + pin i c = update x i (a+c) := by
    funext j
    by_cases h : j = i <;> simp [h,pin]
  simpa only [grow,tail,he,update_self,update_idem,zero_add,start] using h i (update x i a,0) c

variable {R : Cochain b (n+1) V}

lemma AllSplit.head (h : AllSplit B D R) (x : Args b n) (a c : L b) :
    B.near D (start R (push (a+c) x) - start R (push a x) - R (push c x,a)) := by
  simpa only [update_push_zero] using h.set 0 (push 0 x) a c

lemma AllSplit.norm (h : AllSplit B D R) (x : Args b n) : B.near D (start R (push 0 x)) := by
  simpa only [zero_add,sub_self,zero_sub,neg_neg,start] using B.inv (h.head x 0 0)

lemma AllSplit.coc (h : AllSplit B D R) (x : Args b n) (i : Fin n) (a c d : L b) :
    B.near (D+D) (assoc (pairAt (start R) x i) a c d) := by
  have h₁ := h.head (update x i d) c a
  have h₂ := h.set i.succ (push a x) c d
  rw [add_comm c a] at h₁
  simp only [update_push_succ] at h₂
  refine change_near (B.minus h₁ h₂) ?_
  unfold assoc pairAt
  abel

def initCost (j : ℕ) := 4*count j + 2

variable [Module ℚ V] (hB : Short.Lift.Stable B)
include hB

lemma AllPerm.close {R : Cochain b n V} (h : AllPerm B D R) (x : Args b n) :
    B.near (count n * D) (symmetrize (start R) x - start R x) :=
  average_close hB (f := fun σ => start R (x ∘ σ)) (fun σ => h σ (x,0))

theorem anchored (h : AllSplit B D R) (hp : AllPerm B D R) (N : ℕ) :
    Rule B (initCost (n+1)*D) N (symmetrize (start R)) ∧
    Normal B (initCost (n+1)*D) N (symmetrize (start R)) := by
  have he := hp.close hB
  constructor
  · refine ⟨symmetrize_sym _,?_⟩
    intro x i _ a c d _ _ _
    have e (s t : L b) := he (push s (update x i t))
    have hu := B.minus (B.minus (B.triangle (e a c) (e (a+c) d)) (e c d)) (e a (c+d))
    refine B.mono ?_ (change_near (B.triangle hu (h.coc x i a c d)) ?_)
    · unfold initCost; exact le_of_eq (by ring)
    unfold assoc pairAt
    abel
  intro x _
  have hn := B.triangle (he (push 0 x)) (h.norm x)
  rw [sub_add_cancel] at hn
  exact B.mono (by unfold initCost; nlinarith) hn

#print axioms anchored
end Cyclic.Orders.Agreement.Primitive
end
