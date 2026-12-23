import OrdersResponseGrid
import OrdersGowersAgreementAnchor

/-! One incoming neighbourhood works for a fixed number of
partner draws, with a separate bound at every retained point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {H : Type} [AddCommGroup H] [Fintype H]

def eligible (D : Point H → Prop) (n : ℕ) (a u : Point H) :=
  eps n ≤ pr (fun c => Slice D a u c (a+u-c))

def swapCompletion (H : Type) [AddCommGroup H] :
    Point (Point H) ≃ Point (Point H) where
  toFun z := (z.1,z.2.1+z.2.2-z.1,z.2.1)
  invFun z := (z.1,z.2.2,z.1+z.2.1-z.2.2)
  left_inv z := by
    rcases z with ⟨a,b,c⟩
    exact Prod.ext rfl (Prod.ext rfl (show a+(b+c-a)-b=c by abel))
  right_inv z := by
    rcases z with ⟨a,b,c⟩
    exact Prod.ext rfl (Prod.ext (show c+(a+b-c)-a=b by abel) rfl)

theorem eligible_density {n : ℕ} {D : Point H → Prop} (h : eps n ≤ pr D) :
    eps (64*n+1) ≤ pr (fun z : Point H × Point H => eligible D (64*n+1) z.1 z.2) := by
  have h₀ : eps (64*n) ≤ pr (fun z : Point (Point H) => Full D z.2.1 z.2.2 z.1) := by
    rw [Nat.mul_comm 64,eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le h _).trans (grid_density D)
  let P := fun z : (Point H × Point H) × Point H =>
    Slice D z.1.1 z.1.2 z.2 (z.1.1+z.1.2-z.2)
  have he : eps (64*n) ≤ pr P := by
    rw [← Ordered.pr_bij ((swapCompletion H).trans (Equiv.prodAssoc _ _ _).symm) P]
    apply h₀.trans
    refine Cube.pr_mono ?_
    intro z hz
    change Slice D z.1 (z.2.1+z.2.2-z.1) z.2.1 (z.1+(z.2.1+z.2.2-z.1)-z.2.1)
    rw [show z.1+(z.2.1+z.2.2-z.1)-z.2.1=z.2.2 by abel]
    exact hz
  exact Ordered.prune_fibre (P:=P) he

theorem neighborhood {n : ℕ} {D : Point H → Prop} (h : eps n ≤ pr D)
    {θ : ℝ} (ht : 0 < θ) :
    let R := eligible D (64*n+1)
    let δ := eps (64*n+2)
    ∃ N : Point H → Prop, δ ≤ pr N ∧ (∀ a, N a → D a) ∧
      ∀ a, N a → pr (fun b => N b ∧ Cube.bad R (δ*θ) a b) ≤ θ := by
  intro R δ
  have hδ : 0 < δ := eps_pos _
  have h₀ : 2*δ ≤ pr (fun z : Point H × Point H => R z.1 z.2) := by
    have he : 2*δ = eps (64*n+1) := by
      unfold δ eps
      rw [show 64*n+2=64*n+1+1 by omega,pow_succ]
      field_simp
    exact he.le.trans (eligible_density h)
  let N := Cube.clean R θ (δ*θ)
  have hs (a) : pr (R a) ≤ pr (fun u => N u a) + δ :=
    Agreement.Start.trim R ht hδ a
  rw [Cube.pr_pair R] at h₀
  have ht' := h₀.trans ((Law.unif _).avg_mono (fun a _ => hs a))
  rw [Law.avg_add,Law.avg_const,← Cube.pr_pair (fun a u => N u a),
    Cube.pr_pair_rev (fun a u => N u a)] at ht'
  obtain ⟨u,_,hu⟩ := exists_max_image univ (fun u => pr (N u)) univ_nonempty
  have h₁ := (Law.unif _).avg_of_le (f := fun u => pr (N u)) (fun u _ => hu u (mem_univ _))
  refine ⟨N u,by linarith,?_,?_⟩
  · intro a ha
    obtain ⟨c,hc⟩ := Cube.pr_exists ((eps_pos _).trans_le ha.1)
    exact hc _ _ _ (by simp) (by simp) (by simp)
  intro a ha
  exact (Cube.pr_le _ _).mpr (Cube.clean_pair R _ _ _ _ ha)

#print axioms eligible_density
#print axioms neighborhood
end Cyclic.Orders.Joint.Response
end
