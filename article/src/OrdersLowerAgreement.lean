import OrdersAgreementDefs
import OrdersFibreAgreement

/-! The real sparse theorem on the first prime-power domain supplies
the fibre theorem with the very same budgets. Exact equality on the
chosen set makes the integer discrepancy identically zero. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Gowers.Glue
set_option autoImplicit false

private def AtModulus (r t c m : ℕ) [NeZero m] : Prop :=
  ∀ (A : X m r → Prop) (q : X m r → ℝ),
    Sharp.eps t ≤ Cube.pr (exactCube (d := r+1) A q) →
      ∃ (B : X m r → Prop) (f : X m r → ℝ), (∀ x, B x → A x) ∧
        Sharp.eps (c*t) ≤ Cube.pr B ∧ NP r (t^c) f ∧ ∀ x, B x → q x = f x

private lemma at_prime {p r t c : ℕ} [NeZero p] (h : AtModulus r t c (p^1)) :
    AtModulus r t c p := by
  have e (m : ℕ) [NeZero m] (hm : m = p) : AtModulus r t c m → AtModulus r t c p := by
    subst m
    exact id
  exact e _ (pow_one p) h

theorem to_agreement {r : ℕ} (h : SparseReal (r+1) 1 r) : Fibre.Agreement r := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c,hc,?_⟩
  intro t ht
  obtain ⟨P,hP⟩ := hs t ht
  refine ⟨P,?_⟩
  intro p hp hlarge A q _ he
  have hr : AtModulus r t c p := at_prime (hP hlarge)
  obtain ⟨B,f,hB,hμ,⟨d,hd,G,hG,hC,g,hg,hb,F,hF,hf⟩,heq⟩ := hr A q he
  rw [Nat.mul_comm c t] at hμ
  refine ⟨B,hB,hμ,d,hd,G,hG,hC,g,hg,F,hF,fun x hx => ⟨hb x,0,?_⟩⟩
  rw [heq x hx,hf,sub_self,Int.cast_zero]

#print axioms to_agreement
end Cyclic.Orders.Agreement
end
