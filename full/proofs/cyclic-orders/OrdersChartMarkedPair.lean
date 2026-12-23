import OrdersChartMarked

/-! The same stable chart works on both axes of a dense pair graph.
Only the pair set changes, and the two marked sets are independent
of all choices of reference points. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Cube (pr)
variable [NeZero p] {Z : ZMod p → Vec r} {v : ℕ}

theorem marked_pair (hz : Lifts n Z) (hs : StableGrid n Z)
    {D : ZMod p × ZMod p → Prop} (hd : eps v ≤ pr D) :
    ∃ P Q, marked Z n P ∧ marked Z n Q ∧
      eps (v+4*n) ≤ pr (fun z => D z ∧ P z.1 ∧ Q z.2) := by
  obtain ⟨P,hP,h₀⟩ := stable_part hz hs D
  let S := fun z => D z ∧ P z.1
  let e := Equiv.prodComm (ZMod p) (ZMod p)
  obtain ⟨Q,hQ,h₁⟩ := stable_part hz hs (S ∘ e)
  have he : pr (S ∘ e) = pr S := Cube.pr_equiv e S
  rw [he] at h₁
  refine ⟨P,Q,hP,hQ,?_⟩
  have hw : eps (v+4*n) = eps v * eps n * eps n * eps n * eps n := by
    rw [eps,eps,eps,pow_add,Nat.mul_comm 4 n,pow_mul]
    field_simp
  rw [hw,← Cube.pr_equiv e (fun z => D z ∧ P z.1 ∧ Q z.2)]
  have hm := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (eps_pos n).le) (eps_pos n).le).trans h₀
  have ht := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (eps_pos n).le) (eps_pos n).le).trans h₁
  exact ht.trans (Cube.pr_mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩))

#print axioms marked_pair
end Cyclic.Orders.Joint.Chart
end
