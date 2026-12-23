import OrdersChartJoin
import OrdersOrderedNearFour

/-! A stack of finitely many lists can be made stable in one
step, with a common enlargement for all the tests. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open NearFour (Vec Lifts StableGrid)
open NearFour.PairProof (front)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n m l : ℕ}

theorem Tests.all [NeZero p] (Q : Fin (m+1) → Pairs p → Prop)
    (h : ∀ i, Tests p n (Q i)) :
    Tests p ((m+1)*n) (fun q => ∀ i, Q i q) := by
  induction m with
  | zero =>
    rw [show (0+1)*n=n by simp]
    apply (h 0).mono
    intro q hq i
    rwa [show i = 0 by omega]
  | succ m ih =>
    rw [add_mul _ 1 n,one_mul,add_comm _ n]
    apply ((h 0).and (ih (fun i => Q i.succ) (fun i => h i.succ))).mono
    intro q hq i
    cases i using Fin.cases with
    | zero => exact hq.1
    | succ j => exact hq.2 j

theorem Tests.stable :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ, ∀ {p : ℕ}
      [Fact (Nat.Prime p)], R ≤ p → ∀ {Q : Pairs p → Prop}, Tests p n Q →
      ∃ d : ℕ, ∃ Z : ZMod p → Vec d, Lifts (C*n) Z ∧ StableGrid (C*n) Z ∧
      ∀ q : Pairs p, q.value Z = 0 → Q q := by
  obtain ⟨C,hC,h⟩ := NearFour.stable_grid 1 le_rfl
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  rintro p _ hp Q ⟨d,X,hx,hq⟩
  obtain ⟨e,Z,hz,ht,he⟩ := hR hp X (by rwa [one_mul])
  refine ⟨_,Z,hz,ht,fun q h' => hq q ?_⟩
  exact q.push (front d e).toAddMonoidHom Z X (fun x => funext (he x)) h'

#print axioms Tests.stable
end Cyclic.Orders.Joint.Response
end
