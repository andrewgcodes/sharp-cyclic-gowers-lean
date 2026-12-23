import OrdersGowersCollision

/-! A Cartesian grid of affine cubes on a product of finite groups.
Independently activate every pair of a bit and a factor. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Grid
open Finset Completion
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k : ℕ} {G : Fin s → Type} [∀ i, AddCommGroup (G i)]
abbrev Product (G : Fin s → Type) := ∀ i, G i
abbrev Cells (s k : ℕ) := Finset (Fin k × Fin s)

def grid (a : Params k (Product G)) (w : Fin s → Word k) : Product G :=
  fun i => a.2 i + ∑ j ∈ w i, a.1 j i

def cell (h : Fin k → Product G) (w : Fin s → Word k) (z : Fin k × Fin s) : Product G :=
  if z.1 ∈ w z.2 then Pi.single z.2 (h z.1 z.2) else 0

def test (P : Product G → Prop) (D : Cells s k) (a : Params k (Product G)) :=
  ∀ w, P (a.2 + ∑ z ∈ D, cell a.1 w z)

lemma grid_eq (a : Params k (Product G)) (w : Fin s → Word k) :
    a.2 + ∑ z, cell a.1 w z = grid a w := by
  funext i
  rw [Pi.add_apply,grid,Finset.sum_apply,Fintype.sum_prod_type]
  congr 1
  have he (j : Fin k) :
      ∑ u, cell a.1 w (j,u) i = if j ∈ w i then a.1 j i else 0 := by
    rw [Fintype.sum_eq_single i]
    · simp only [cell,ite_apply,Pi.single_eq_same,Pi.zero_apply]
    · intro u hu
      simp only [cell,ite_apply,Pi.single_eq_of_ne (Ne.symm hu),Pi.zero_apply,ite_self]
  simp only [he,← sum_filter]
  rw [show univ.filter (fun j => j ∈ w i) = w i by ext; simp]

def switch (j : Fin k) (i : Fin s) (a : Params k (Product G) × G i) :
    Params k (Product G) × G i :=
  ((Function.update a.1.1 j (Function.update (a.1.1 j) i a.2),a.1.2),a.1.1 j i)

omit [∀ i, AddCommGroup (G i)] in
lemma switch_inv (j : Fin k) (i : Fin s) : Function.Involutive (switch (G := G) j i) := by
  rintro ⟨⟨h,x⟩,t⟩
  simp [switch,Function.update_idem]

def lift (k : ℕ) (G : Fin s → Type) [∀ i, AddCommGroup (G i)] (i : Fin s) :
    G i →+ Params k (Product G) :=
  AddMonoidHom.mk' (fun t => (0,Pi.single i t)) (by
    intro x y
    simp only [Pi.single_add,Prod.mk_add_mk,zero_add])

lemma add_cell (P : Product G → Prop) {D : Cells s k} {j : Fin k} {i : Fin s}
    (hi : (j,i) ∉ D) (a : Params k (Product G)) (t : G i)
    (h : test P D a) (ht : test P D (a + lift k G i t)) :
    test P (insert (j,i) D) (switch j i (a,t)).1 := by
  let h' := Function.update a.1 j (Function.update (a.1 j) i t)
  intro w
  have hx : ∑ z ∈ D, cell h' w z = ∑ z ∈ D, cell a.1 w z := by
    apply sum_congr rfl
    rintro ⟨b,u⟩ hu
    by_cases hb : b = j
    · subst b
      have hu' : u ≠ i := fun he => hi (he ▸ hu)
      simp only [cell,h',Function.update_self,Function.update_of_ne hu']
    · simp only [cell,h',Function.update_of_ne hb]
  change P (a.2 + ∑ z ∈ insert (j,i) D, cell h' w z)
  rw [sum_insert hi,hx,← add_assoc]
  have he : h' j i = t := by simp [h']
  by_cases hw : j ∈ w i
  · rw [show cell h' w (j,i) = Pi.single i t by simp only [cell,hw,if_true,he]]
    simpa only [lift,AddMonoidHom.mk'_apply,Prod.fst_add,Prod.snd_add,add_zero] using ht w
  · rw [show cell h' w (j,i) = 0 by simp only [cell,hw,if_false],add_zero]
    exact h w

variable [∀ i, Fintype (G i)]

lemma activate (P : Product G → Prop) {D : Cells s k} {j : Fin k} {i : Fin s}
    (hi : (j,i) ∉ D) :
    (pr (test P D))^2 ≤ pr (test P (insert (j,i) D)) := by
  apply (translate_sq (test P D) (lift k G i)).trans
  let Q := fun a : Params k (Product G) × G i => test P (insert (j,i) D) a.1
  rw [← Cube.pr_pad (test P (insert (j,i) D)) (G i),← Cube.pr_equiv (switch_inv j i).toPerm Q]
  exact Cube.pr_mono fun z h => add_cell P hi z.1 z.2 h.1 h.2

lemma test_mass (P : Product G → Prop) (D : Cells s k) :
    (pr P)^(2^D.card) ≤ pr (test P D) := by
  induction D using Finset.induction_on with
  | empty =>
    have he : test P (∅ : Cells s k) = fun a => P a.2 := by
      funext a
      simp [test]
    rw [card_empty,pow_zero,pow_one,he,Cube.pr_pair (fun (_ : Fin k → Product G) x => P x),
      Law.avg_const]
  | @insert z D hz ih =>
    rcases z with ⟨j,i⟩
    rw [card_insert_of_notMem hz,pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Cube.pr_range _).1 _) ih 2).trans (activate P hz)

theorem mass (P : Product G → Prop) :
    (pr P)^(2^(k*s)) ≤ pr (fun a : Params k (Product G) => ∀ w, P (grid a w)) := by
  have h := test_mass P (univ : Cells s k)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h.trans (Cube.pr_mono fun a ha w => by rw [← grid_eq]; exact ha w)

#print axioms mass
end Cyclic.Orders.Coefficients.Grid
end
