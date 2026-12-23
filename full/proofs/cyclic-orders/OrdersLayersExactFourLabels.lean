import OrdersLayersExactFourOutput
import OrdersPeel
import GowersOrthogonality

/-! Draw independent labels for the four corners, then fix all four
at once by averaging over the original base and edge. The lower bound
uses no uniformity of the edge set beyond its stated density. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {p n m r M k : ℕ}

theorem pr_prod (A : X → Prop) (B : Y → Prop) :
    Cube.pr (fun z : X × Y => A z.1 ∧ B z.2) = Cube.pr A * Cube.pr B := by
  rw [pr_expect,← univ_product_univ,expect_product,pr_expect,pr_expect,expect_mul]
  apply expect_congr rfl
  intro x _
  by_cases hx : A x <;> simp [hx]

theorem freeze {E : X → Prop} (R : X → Y → Prop)
    (hE : eps k ≤ Cube.pr E) (h : ∀ x, eps n ≤ Cube.pr (R x)) :
    ∃ y, eps (k+n) ≤ Cube.pr (fun x => E x ∧ R x y) := by
  have hw : eps (k+n) = eps k * eps n := by unfold eps; rw [pow_add]; ring
  suffices eps (k+n) ≤ 𝔼 y, Cube.pr (fun x => E x ∧ R x y) by
    obtain ⟨y,_,hy⟩ := exists_le_of_le_expect univ_nonempty this
    exact ⟨y,hy⟩
  rw [hw]
  refine (mul_le_mul_of_nonneg_right hE (eps_pos _).le).trans ?_
  simp only [pr_expect]
  rw [expect_comm,expect_mul]
  apply expect_le_expect
  intro x _
  by_cases hx : E x
  · simpa only [pr_expect,hx,true_and,if_true,one_mul] using h x
  simp [hx]

variable [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
    {Z : ZMod p → Vec m} {small : Vec m → Prop}
    (A : Charts n M γ χ Z small)

abbrev Labels := A.I × A.I × A.I × A.I

def hits (s₁ s₂ : ZMod p) (h : ZMod p × ZMod p) (x : ZMod p) (i : Labels A) : Prop :=
  let a := A.ray s₁ h.1
  let b := A.ray s₂ h.2
  let X := A.base x
  Hit γ χ n A.R (A.u i.1) (A.w i.1) x X ∧
  Hit γ χ n A.R (A.u i.2.1) (A.w i.2.1) (x+h.1) (X+a) ∧
  Hit γ χ n A.R (A.u i.2.2.1) (A.w i.2.2.1) (x+h.2) (X+b) ∧
  Hit γ χ n A.R (A.u i.2.2.2) (A.w i.2.2.2) (x+h.1+h.2) (X+a+b)

lemma hits_pr (s₁ s₂ : ZMod p) (h : ZMod p × ZMod p) (x : ZMod p) :
    eps (n*4) ≤ Cube.pr (hits A s₁ s₂ h x) := by
  let T := fun y z i => Hit γ χ n A.R (A.u i) (A.w i) y z
  let X := A.base x
  let a := A.ray s₁ h.1
  let b := A.ray s₂ h.2
  let W := T (x+h.1+h.2) (X+a+b)
  let V := T (x+h.2) (X+b)
  let U := T (x+h.1) (X+a)
  let R := T x X
  change _ ≤ Cube.pr (fun i : Labels A => R i.1 ∧ U i.2.1 ∧ V i.2.2.1 ∧ W i.2.2.2)
  rw [pr_prod R (fun j : A.I × A.I × A.I => U j.1 ∧ V j.2.1 ∧ W j.2.2),pr_prod U (fun j : A.I × A.I => V j.1 ∧ W j.2),
    pr_prod V W,eps_pow]
  have e := (eps_pos n).le
  have hh := A.hit_two x s₁ h.1 s₂ h.2
  have hl : eps n * (eps n * (eps n * eps n)) ≤
      Cube.pr R * (Cube.pr U * (Cube.pr V * Cube.pr W)) := by
    exact mul_le_mul (A.hit x) (mul_le_mul (A.hit_one x s₁ h.1)
      (mul_le_mul (A.hit_one x s₂ h.2) hh e (Cube.pr_range _).1)
      (mul_nonneg e e) (Cube.pr_range _).1) (mul_nonneg e (mul_nonneg e e)) (Cube.pr_range _).1
  exact (by ring : eps n ^ 4 = eps n * (eps n * (eps n * eps n))).le.trans hl

theorem select_labels (s₁ s₂ : ZMod p) {E : ZMod p × ZMod p → Prop}
    (hE : eps k ≤ Cube.pr E) :
    ∃ i : Labels A, eps (k+n*4) ≤
      Cube.pr (fun z : (ZMod p × ZMod p) × ZMod p => E z.1 ∧ hits A s₁ s₂ z.1 z.2 i) := by
  have he : eps k ≤ Cube.pr (fun z : (ZMod p × ZMod p) × ZMod p => E z.1) := by
    apply hE.trans_eq
    simpa only [and_true,Cube.pr_true,mul_one] using (pr_prod E (fun _ : ZMod p => True)).symm
  exact freeze (fun z => hits A s₁ s₂ z.1 z.2) he (fun z => hits_pr A s₁ s₂ z.1 z.2)

#print axioms select_labels
end Cyclic.Orders.NearFour.Exact.Cubic
end
