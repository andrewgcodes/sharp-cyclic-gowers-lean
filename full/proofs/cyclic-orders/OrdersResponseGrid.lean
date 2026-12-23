import OrdersResponseDensity

/-! Three independent additive completions. Each coordinate is
averaged while keeping the whole history in the other two. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {H : Type} [AddCommGroup H] [Fintype H]

def transpose (H : Type) : Point (Point H) ≃ Point (Point H) where
  toFun u := ((u.1.1,u.2.1.1,u.2.2.1),(u.1.2.1,u.2.1.2.1,u.2.2.2.1),
    (u.1.2.2,u.2.1.2.2,u.2.2.2.2))
  invFun u := ((u.1.1,u.2.1.1,u.2.2.1),(u.1.2.1,u.2.1.2.1,u.2.2.2.1),
    (u.1.2.2,u.2.1.2.2,u.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma again {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (D : A × B × H → Prop) :
    pr D ^ 4 ≤ pr (fun z : Point H × A × B => complete (fun w => D (z.2.1,z.2.2,w)) z.1) := by
  have h := slices (fun t : A × B => fun w => D (t.1,t.2,w))
  rw [show pr (fun z : (A × B) × H => D (z.1.1,z.1.2,z.2)) = pr D from
    Ordered.pr_bij (Equiv.prodAssoc A B H) D] at h
  exact h.trans_eq (Ordered.pr_bij (Equiv.prodComm (A × B) (Point H))
    (fun z => complete (fun w => D (z.2.1,z.2.2,w)) z.1))

theorem grid_density (D : Point H → Prop) :
    pr D ^ 64 ≤ pr (fun z : Point (Point H) => Full D z.2.1 z.2.2 z.1) := by
  let Q := fun z : Point H × H × H => complete (fun w => D (z.2.1,z.2.2,w)) z.1
  let R := fun z : Point H × Point H × H => complete (fun b => Q (z.2.1,z.2.2,b)) z.1
  let T := fun z : Point (Point H) => complete (fun a => R (z.2.1,z.2.2,a)) z.1
  have h₁ : pr D ^ 4 ≤ pr Q := again D
  have h₂ : pr Q ^ 4 ≤ pr R := again Q
  have h₃ : pr R ^ 4 ≤ pr T := again R
  have h : pr D ^ 64 ≤ pr T := by
    rw [show 64=4*4*4 from rfl,pow_mul,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (Cube.pr_range D).1 _) _ : 0 ≤ (pr D ^ 4)^4)
      ((pow_le_pow_left₀ (pow_nonneg (Cube.pr_range D).1 _ : 0 ≤ pr D ^ 4) h₁ 4).trans h₂) 4).trans h₃
  rw [← Cube.pr_equiv (transpose H) T] at h
  exact h.trans (Cube.pr_mono fun z hz a b w ha hb hw => hz a ha b hb w hw)

#print axioms grid_density
end Cyclic.Orders.Joint.Response
end
