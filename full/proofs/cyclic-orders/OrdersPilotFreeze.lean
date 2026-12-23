import OrdersPilotChange

/-! Average a qualifying pilot against a second incidence of
the same pattern. The second pilot need not use the first
pilot's generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pilot
open Finset Counting
open Cube (pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [Fintype H] [Fintype X] [Nonempty X]
  {n k : ℕ}

def cost (n k : ℕ) := (n+1+price (n+1) k)*2

def pair (H X : Type) (k : ℕ) :
    (X × Pattern H k) × H × X ≃ (H × Pattern H k) × X × X where
  toFun z := ((z.2.1,z.1.2),z.1.1,z.2.2)
  invFun z := ((z.2.1,z.1.2),z.1.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1100000 in
theorem freeze (D : X → H → Prop) (hd : eps n ≤ pr (Function.uncurry D))
    (W : X → (Fin k → H) → Prop)
    (hw : ∀ t, eps (n+1) ≤ pr (D t) →
      ∀ [Nonempty (Subtype (D t))], 99/100 ≤ pr (fun a : Fin k → Subtype (D t) =>
        W t (fun i => a i))) :
    ∃ t : X, ∃ u : Pattern H k, eps (n+1) ≤ pr (D t) ∧
      eps (cost n k) ≤ pr (fun z : H × X =>
        record (D t) z.1 u ∧ W t (partner z.1 u) ∧ record (D z.2) z.1 u) := by
  let T := fun t => eps (n+1) ≤ pr (D t)
  have hT : eps (n+1) ≤ pr T := Ordered.prune_fibre (P:=Function.uncurry D) hd
  let F := fun (y : H × Pattern H k) t => T t ∧ record (D t) y.1 y.2 ∧ W t (partner y.1 y.2)
  have h (t : X) (ht : T t) :
      eps (price (n+1) k) ≤ pr (fun y => F y t) := by
    obtain ⟨x,hx⟩ := Cube.pr_exists ((eps_pos _).trans_le ht)
    let _ : Nonempty (Subtype (D t)) := ⟨⟨x,hx⟩⟩
    exact (patterns (D t) ht (W t) (hw t ht)).trans (Cube.pr_mono fun _ h => ⟨ht,h⟩)
  have ha := (mul_le_mul_of_nonneg_right hT (eps_pos (price (n+1) k)).le).trans
    (Cube.pr_partial T (fun t y => F y t) h)
  rw [← Ordered.eps_add',Cube.pr_pair_rev (fun t y => F y t)] at ha
  have hb := (pow_le_pow_left₀ (eps_pos _).le ha 2).trans
    ((Law.unif _).avg_sq (fun y => pr (F y)))
  let E := fun z : (H × Pattern H k) × X × X => F z.1 z.2.1 ∧ F z.1 z.2.2
  have he : eps (cost n k) ≤ pr E := by
    unfold E
    rw [cost,eps_pow,Cube.pr_pair (fun y (z : X × X) => F y z.1 ∧ F y z.2)]
    simpa only [sq,← NearFour.Exact.Cubic.pr_prod] using hb
  obtain ⟨⟨t,u⟩,hu⟩ := Ordered.choose_fibre (P:=E ∘ pair H X k)
    (he.trans_eq (Ordered.pr_bij (pair H X k) E).symm)
  obtain ⟨z,hz⟩ := Cube.pr_exists ((eps_pos _).trans_le hu)
  exact ⟨t,u,hz.1.1,hu.trans (Cube.pr_mono fun _ h =>
    ⟨h.1.2.1,h.1.2.2,h.2.2.1⟩)⟩

#print axioms freeze
end Cyclic.Orders.Joint.Pilot
end
