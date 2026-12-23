import OrdersDefs

/-! A cover of the derivative labels. At each step only the
base vertex is removed from the event being counted. -/
noncomputable section
namespace Cyclic.Orders
open Finset Sharp Cube
open scoped Classical
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n k : ℕ}

lemma eps_le {a b : ℕ} (h : a ≤ b) : eps b ≤ eps a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_pow (m n : ℕ) : eps (m*n) = eps m ^ n := by
  rw [eps,eps,pow_mul,div_pow,one_pow]

lemma split_pr {Ω : Type} [Fintype Ω] [Nonempty Ω] (R S : Ω → Prop)
    (hs : ∀ x, S x → R x) :
    pr R = pr S + pr (fun x => R x ∧ ¬S x) := by
  simp only [pr_num,← add_div]
  rw [Counting.num_split R S]
  exact congrArg (fun z => (z+_)/_) (congrArg Counting.num
    (funext fun x => propext (and_iff_right_of_imp (hs x))))

lemma prune (A : H → Prop) (q : H → V) {δ τ : ℝ} (hδ : 0 < δ)
    (r : ℕ)
    (h : ∀ R : H → Prop, (∀ x, R x → A x) →
      δ ≤ pr (fun x : Params k H => exactCube A q x ∧ R x.2) →
      ∃ S : H → Prop, (∀ x, S x → R x) ∧ τ ≤ pr S ∧ On q S r)
    (l : ℕ) (R : H → Prop) (hr : ∀ x, R x → A x) (hl : pr R ≤ l*τ) :
    ∃ W : Fin l → Submodule ℚ V, (∀ t, Module.Finite ℚ (W t)) ∧
      (∀ t, Module.finrank ℚ (W t) ≤ r) ∧
      pr (fun x : Params k H => exactCube A q x ∧ R x.2 ∧ ¬∃ t, q x.2 ∈ W t) ≤ δ := by
  induction l generalizing R with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hl
    have he (x) : ¬R x := fun hx => (not_lt_of_ge hl)
      (Law.prob_pos _ R (Law.unif_positive x) hx)
    refine ⟨Fin.elim0,fun t => Fin.elim0 t,fun t => Fin.elim0 t,?_⟩
    simp only [he,and_false,false_and]
    simpa [pr_num,Counting.num_sum] using hδ.le
  | succ l ih =>
    by_cases hlarge : δ ≤ pr (fun x : Params k H => exactCube A q x ∧ R x.2)
    · obtain ⟨S,hs,hden,W,hfin,hsize,hW⟩ := h R hr hlarge
      rw [split_pr R S hs,Nat.cast_succ,add_mul,one_mul] at hl
      obtain ⟨Y,hy,hY,hy'⟩ := ih (fun x => R x ∧ ¬S x) (fun x hx => hr x hx.1) (by linarith)
      let F := Fin.cons (α := fun _ : Fin (l+1) => Submodule ℚ V) W Y
      refine ⟨F,Fin.cases hfin (fun i => hy i),Fin.cases hsize (fun i => hY i),?_⟩
      refine (pr_mono ?_).trans hy'
      intro x hx
      exact ⟨hx.1,⟨hx.2.1,fun he => hx.2.2 ⟨0,hW _ he⟩⟩,
        fun ⟨i,hi⟩ => hx.2.2 ⟨i.succ,by simpa [F] using hi⟩⟩
    · exact ⟨fun _ => ⊥,fun _ => inferInstance,fun _ => by simp,
        (pr_mono fun _ hx => ⟨hx.1,hx.2.1⟩).trans (le_of_not_ge hlarge)⟩

def Reflection (k : ℕ) : Prop :=
  ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    (A R : H → Prop) (q : H → V), (∀ x, R x → A x) →
    pr (fun x : Params k H => exactCube A q x ∧ R x.2)^(2^k) ≤ pr (exactCube (d := k) R q)

theorem derivative_lists (h : Sparse k) (hf : Reflection k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
      [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V] (A : H → Prop) (q : H → V),
      ∃ B : H → H → Prop, DiffList q B (2^(C*n)) (C*n^C) ∧ ∀ u,
        pr (fun z : Params k H => exactCube (fun y => A y ∧ A (y+u))
          (fun y => q (y+u)-q y) z ∧ ¬ B u z.2) ≤ eps n := by
  obtain ⟨c,hc,hs⟩ := h
  let C := c*(2^k)^c
  have hlow : c*2^k ≤ C :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hcC : c ≤ C := (Nat.le_mul_of_pos_right _ (by positivity)).trans hlow
  refine ⟨C,hc.trans hcC,?_⟩
  intro n hn H V _ _ _ _ A q
  let D u y := A y ∧ A (y+u)
  let Q u y := q (y+u)-q y
  have step (u : H) (R : H → Prop) (hR : ∀ x, R x → D u x)
      (he : eps n ≤ pr (fun z : Params k H => exactCube (D u) (Q u) z ∧ R z.2)) :
      ∃ S : H → Prop, (∀ x, S x → R x) ∧ eps (C*n) ≤ pr S ∧ On (Q u) S (C*n^C) := by
    have ht := (pow_le_pow_left₀ (eps_pos n).le he (2^k)).trans (hf _ _ _ hR)
    rw [← eps_pow,Nat.mul_comm n] at ht
    obtain ⟨S,h₁,h₂,W,h₃,h₄,h₅⟩ :=
      hs (hn.trans (Nat.le_mul_of_pos_left n (by positivity))) R (Q u) ht
    refine ⟨S,h₁,(eps_le ?_).trans h₂,W,h₃,h₄.trans ?_,h₅⟩
    · rw [← mul_assoc]
      exact Nat.mul_le_mul_right n hlow
    · rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) hcC)
  have ht (u) : pr (D u) ≤ ((2^(C*n):ℕ):ℝ)*eps (C*n) := by
    rw [eps,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_self (by positivity)]
    exact (pr_range _).2
  choose W hW using fun u => prune (τ := eps (C*n)) (D u) (Q u) (eps_pos n)
    (C*n^C) (step u) (2^(C*n)) (D u) (fun _ => id) (ht u)
  refine ⟨fun u x => ∃ t, Q u x ∈ W u t,
    fun u => ⟨W u,(hW u).1,(hW u).2.1,fun _ hx => hx⟩,?_⟩
  intro u
  refine (pr_mono ?_).trans (hW u).2.2
  intro x hx
  exact ⟨hx.1,by simpa [slot,Gowers.vertex] using hx.1.1 ∅,hx.2⟩

#print axioms derivative_lists
end Cyclic.Orders
end
