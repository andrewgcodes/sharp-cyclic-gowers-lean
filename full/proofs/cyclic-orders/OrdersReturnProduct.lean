import OrdersReturnAffine

/-! Heterogeneous products. Each coordinate of the table on a product of
groups can be lifted to the full product. A random completion of the
off-diagonal coordinates preserves density, and the chosen section is affine. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered Module
namespace Product
variable {G : Fin s → Type}

def diag (x : Steps s (∀ j, G j)) : ∀ j, G j := fun i => x i i

def fill (z : Steps s (∀ j, G j)) (x : ∀ j, G j) : Steps s (∀ j, G j) :=
  fun i => Function.update (z i) i (x i)

def shuffle (G : Fin s → Type) :
    (∀ j, G j) × Steps s (∀ j, G j) ≃ (∀ j, G j) × Steps s (∀ j, G j) where
  toFun a := (diag a.2,fill a.2 a.1)
  invFun a := (diag a.2,fill a.2 a.1)
  left_inv := by rintro ⟨x,z⟩; apply Prod.ext <;> funext i <;> simp [diag,fill]
  right_inv := by rintro ⟨x,z⟩; apply Prod.ext <;> funext i <;> simp [diag,fill]

variable [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma diagonal (P : (∀ j, G j) → Prop) :
    pr (fun z => P (diag z)) = pr P := by
  rw [← pr_pad P (Steps s (∀ j, G j)),← pr_equiv (shuffle G)]
  change _ = pr (fun a : (∀ j, G j) × Steps s (∀ j, G j) => P (diag a.2))
  rw [pr_pair (fun (_ : ∀ j, G j) z => P (diag z)),Law.avg_const]

lemma section_exists {P : Steps s (∀ j, G j) → Prop} (h : eps n ≤ pr P) :
    ∃ z, eps n ≤ pr (fun x => P (fill z x)) := by
  apply freeze (fun x z => P (fill z x))
  have hh : pr (fun a : (∀ j, G j) × Steps s (∀ j, G j) => P a.2) = pr P := by
    rw [pr_pair (fun (_ : ∀ j, G j) z => P z),Law.avg_const]
  exact h.trans_eq ((pr_equiv (shuffle G) _).trans hh).symm

def Freiman (P : (∀ j, G j) → Prop) (f : (∀ j, G j) → V) :=
  ∀ (i : Fin s) (a b c d : ∀ j, G j), P a → P b → P c → P d →
    (∀ j, j ≠ i → b j = a j ∧ c j = a j ∧ d j = a j) →
    a i + b i = c i + d i → f a + f b = f c + f d

omit [Module ℚ V] [∀ i, Fintype (G i)] in
lemma lift {P : (∀ j, G j) → Prop} {f : (∀ j, G j) → V} (hf : Freiman P f) :
    Separate (P ∘ diag) (f ∘ diag) := by
  intro i e he a b c d ha hb hc hd eq
  apply hf i _ _ _ _ ha hb hc hd
  · intro j hj
    simp [diag,he.2 j hj]
  · simp only [diag,he.1]
    exact congrFun eq i

omit [Module ℚ V] [∀ i, Fintype (G i)] in
lemma restrict {F : Row s (∀ j, G j) V} (h : A s n F) (z : Steps s (∀ j, G j)) :
    A s (3^s*n) (fun a => F (fill z (diag a))) := by
  refine subst_affine h (fun i (t : ∀ j, G j) => Function.update (z i) i (t i)) ?_
  intro i t u
  funext j
  by_cases hj : j = i
  · subst j; simp
  simp [Function.update_of_ne hj]

theorem extension (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {G : Fin s → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {V : Type} [AddCommGroup V]
    [Module ℚ V] (P : (∀ i, G i) → Prop) (f : (∀ i, G i) → V),
      eps n ≤ pr P → Freiman P f →
      ∃ F : (∀ i, G i) → V, A s (C*n) (F ∘ diag) ∧
        eps (C*n) ≤ pr (fun x => P x ∧ F x = f x) := by
  obtain ⟨c,hc,h⟩ := fits s
  have hh : 1 ≤ 3^s := Nat.one_le_pow _ _ (by decide)
  refine ⟨3^s*c,Nat.mul_pos hh hc,?_⟩
  intro n hn G _ _ V _ _ P f hp hf
  obtain ⟨F,hF,hd⟩ := h hn (P ∘ diag) (f ∘ diag)
    (hp.trans_eq (diagonal P).symm) ((lift hf).lines n)
  obtain ⟨z,hz⟩ := section_exists hd
  refine ⟨F ∘ fill z,by rw [mul_assoc]; exact restrict hF z,?_⟩
  rw [mul_assoc]
  refine (eps_le (Nat.le_mul_of_pos_left _ hh)).trans (hz.trans (pr_mono ?_))
  intro x hx
  have he : diag (fill z x) = x := by funext i; simp [diag,fill]
  simpa only [Function.comp_apply,he] using hx

theorem rank (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {G : Fin s → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {V : Type} [AddCommGroup V]
    [Module ℚ V] (P : (∀ i, G i) → Prop) (f : (∀ i, G i) → V),
      eps n ≤ pr P → Freiman P f →
      ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ finrank ℚ W ≤ C*n^s ∧
        eps (C*n) ≤ pr (fun x => P x ∧ f x ∈ W) := by
  obtain ⟨c,hc,h⟩ := freiman_rank s
  refine ⟨c,hc,?_⟩
  intro n hn G _ _ V _ _ P f hp hf
  obtain ⟨W,hW,hd,he⟩ := h hn (P ∘ diag) (f ∘ diag) (hp.trans_eq (diagonal P).symm) (lift hf)
  exact ⟨W,hW,hd,he.trans_eq (diagonal (fun x => P x ∧ f x ∈ W))⟩

#print axioms extension
#print axioms rank
end Product
end Cyclic.Orders.Return
end
