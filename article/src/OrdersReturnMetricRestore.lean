import OrdersReturnMetricRecover
import OrdersOrderedMetricBasic

/-! The final atom only needs approximate fits of the original table
on the active labels. The enlarged cost ball can be chosen after the
single label whose matrix is to be included in the common box. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

variable {U : Type} [AddCommGroup U] [Module ℚ U]

def finishCost (m : ℕ) := 10 * (1 + returnCost m)

theorem restore (hn : 2 ≤ n) {Q : V → Prop} {G : Tab m (r+1) H V}
    (hG : Err m (r+1) n Q G) {T : Tab m r H U} (hT : B m r n T)
    (M : H → U →ₗ[ℚ] V) (S : H → Prop)
    (h : eps n ≤ pr (fun q : Steps m H × H =>
      S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = M q.2 (T q.1 x z))) :
    ∃ b, S b ∧ ∀ C : Balls V, (∀ v, Q v → C.near n v) →
      (∀ p x z, C.near n (M b (T p x z))) →
      ∀ {F : Tab (m+1) r H V} {L : ℕ}, Table (m+1) r n L (C.near n) F →
      (∀ a, S a → Err m r n (C.near n) (slice F a - fun p x z => M a (T p x z))) →
      Err (m+1) r (finishCost m*n) (C.near (finishCost m*n)) F := by
  obtain ⟨b,hb,hr⟩ := recover hn hG hT M S h
  refine ⟨b,hb,?_⟩
  intro C hq hm F L hF hf
  let j := n + returnCost m*n
  have hj : n ≤ j := Nat.le_add_right _ _
  have h' : finishCost m*n = 10*j := by rw [finishCost,mul_assoc,add_mul,one_mul]
  rw [h']
  apply Table.atom (by omega : 1 ≤ j) (hF.mono hj le_rfl (fun _ => C.mono hj))
  refine (eps_le (Nat.le_add_left _ n)).trans ((hr C hq hm).trans (pr_mono ?_))
  intro a ha
  have he := (err_bounds C m r).add (hf a ha.1) ha.2
  rw [sub_add_cancel] at he
  exact he

#print axioms restore
end Cyclic.Orders.Return.Metric
end
