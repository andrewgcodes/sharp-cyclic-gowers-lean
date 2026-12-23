import OrdersForwardChain
import OrdersGowersAgreement
import OrdersFibreSection

/-! Match the exception budget to the original exact cubes on the
anchor set. The alphabet size plays no role in the density loss. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

variable {k j a b c A B n m L : ℕ}

theorem retain {p : ℕ} [Fact (Nat.Prime p)] {h : a ≤ c}
    {V : Domain p a b → Prop} {q g : Domain p a b → ℝ}
    (hv : eps (A*n) ≤ Cube.pr (exactCube (d:=k) V q))
    (hg : ∀ x, V x → g x = q x)
    {Z : Domain p c b → ℝ} {T : Domain p c b → Domain p c b → ℝ}
    (hZ : NP (k-1) L Z) (hT : Choice j L T)
    (he : Cube.pr (fun x => g (project p b h x) ≠ Z x + T x x) ≤ (B:ℝ)*eps m)
    (hc : (2:ℝ)^k * ((B:ℝ)*eps m) ≤ eps (A*n)/2) :
    ∃ S : Domain p c b → Prop, (∀ x, S x → V (project p b h x)) ∧
      eps (A*n+1) ≤ Cube.pr (exactCube (d:=k) S (q ∘ project p b h)) ∧
      Layered k j L S (q ∘ project p b h) := by
  let ρ := project p b h
  let good (x : Domain p c b) := g (ρ x) = Z x + T x x
  let S x := V (ρ x) ∧ good x
  refine ⟨S,fun x hx => hx.1,?_,Z,T,hZ,hT,fun x hx => (hg _ hx.1).symm.trans hx.2⟩
  have hu := Cube.pr_union_bound (P := fun w : Word k => fun y : Params k (Domain p c b) =>
      ¬good (slot w y)) (c := (B:ℝ)*eps m) (fun w =>
        (Moments.pr_slot w (fun x => ¬good x)).le.trans he)
  rw [show Counting.size (Word k) = (2:ℝ)^k by
    simp [Counting.size,Word,Fintype.card_finset]] at hu
  have hv' : eps (A*n) ≤ Cube.pr (exactCube (d:=k) (V ∘ ρ) (q ∘ ρ)) := by
    rwa [map_exact _ (project_onto p b h)]
  have hp := Cube.pr_subtract (Q := inside good) hv'
    ((Cube.pr_mono (fun x hx => not_forall.mp hx.2)).trans (hu.trans hc))
  rw [Return.eps_add,show eps 1 = 1/2 by norm_num [eps]]
  exact (le_trans (by linarith) hp).trans
    (Cube.pr_mono (fun x hx => ⟨fun w => ⟨hx.1.1 w,hx.2 w⟩,hx.1.2⟩))

#print axioms retain
end Cyclic.Orders.Agreement
end
