import OrdersRecloseCorrection

/-! A simultaneous Freiman restriction charges
the number of lists times their bit budget. No cost involves
the number of hidden pair coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open TripleSlope (companion entry)
open Refine (used)
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n m r q a v : ℕ} [NeZero p]
    {S : Sheet p} {D E : Point (ZMod p) → Prop}


theorem cut_family {I : Type} [Fintype I] (X : I → Σ d, ZMod p → Vec d)
    (h : ∀ i, Lifts n (X i).2) (hd : eps v ≤ pr D) :
    ∃ E, (∀ x, E x → D x) ∧ eps (v+(2*n+4)*(3*Fintype.card I)) ≤ pr E ∧
    ∀ j i, Freiman (used E j) (X i).2 := by
  choose c hc using fun i => NearFour.Exact.freiman_color (h i)
  let L := Fin 3 × I → Fin (2^(2*n+4))
  have he : Fintype.card L = 2^((2*n+4)*(3*Fintype.card I)) := by
    simp [L,pow_mul]
  let e := Fintype.equivFinOfCardEq he
  let tag (x : Point (ZMod p)) : L := fun u => c u.2 (entry u.1 x)
  obtain ⟨t,ht⟩ := Ordered.freeze_tag (j:=(2*n+4)*(3*Fintype.card I))
    (fun x => e (tag x)) hd
  let E := fun x => e (tag x) = t ∧ D x
  refine ⟨E,fun _ h => h.2,ht,?_⟩
  intro j i
  have hf : ∀ x, used E j x → c i x = e.symm t (j,i) := by
    rintro x ⟨z,hz,rfl⟩
    rw [← hz.1,Equiv.symm_apply_apply]
  exact fun w x y z hw hx hy hz =>
    hc i _ w x y z (hf _ hw) (hf _ hx) (hf _ hy) (hf _ hz)

#print axioms cut_family

end Cyclic.Orders.Joint.Response
end
