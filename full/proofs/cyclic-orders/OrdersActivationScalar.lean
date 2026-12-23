import OrdersActivationWord

/-! Two distinct uses of the test are isolated here. On an
actual letter charge the scalar and the substituted coefficients.
On formal zero-output letters only the coefficients are charged. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}

namespace ListData
variable {q : X → V} (A : ListData q n m)

theorem actual {P : X → G} {R : AddSubgroup G} (h : respects q P R k)
    (z : Fin A.d → ℤ) (x : X) (c : ℕ)
    (hc : 2^n * cost z + c ≤ 2^k) (hz : c • q x = ev A.U z) :
    ev (A.images P) z - c • P x ∈ R := by
  let a := fun _ : Unit => x
  let w := fun _ : Unit => (c:ℤ)
  have e {Y : Type} [AddCommGroup Y] (f : X → Y) : eval (f ∘ a) w = c • f x := by
    simp [eval,a,w]
  have hd : cost w = c := by simp [cost,w]
  rw [← e]
  exact A.transfer h z a w (by rwa [hd]) (by rw [e,hz])

theorem apply_box {P : X → G} {R : AddSubgroup G} (h : respects q P R k)
    (x : X) (hc : 2^n * (m*2^(8*n)) + 2^(2*n) ≤ 2^k) :
    ∃ z : Fin A.d → ℤ, (∀ i, (z i).natAbs ≤ 2^(8*n)) ∧
      A.D • q x = ev A.U z ∧ ev (A.images P) z - A.D • P x ∈ R := by
  obtain ⟨z,hz,he⟩ := A.contains x
  refine ⟨z,hz,he,A.actual h z x A.D ?_ he⟩
  have hb : cost z ≤ m*2^(8*n) := by
    apply (sum_le_sum (s:=univ) (fun i _ => hz i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ A.rank
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hb) A.bound).trans hc

#print axioms actual
#print axioms apply_box
end ListData
end Cyclic.Orders.Joint.Activation
end
