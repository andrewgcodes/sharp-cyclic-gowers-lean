import OrdersScaledFullAllowance

/-! Apply the second comparison to the retained charts.
The divisibility conditions hold on all participating rows
by the first sampling step. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open Drop (Trio)
variable {C K A t : ℕ} {Q : Pair p → Prop}

section
variable [Fact (Nat.Prime p)]

theorem Source.second {b B L : ℕ} (X : Source π cover F Q n m s L C K t)
    (hn : 1 ≤ n) (hl : l+1 ≤ L)
    (hp : 2^((6*C+5)*n) ≤ p) (hb : 1 ≤ b)
    (hcap : Family π b (six_cost n m X.j X.k l X.a + (K*n+1)+5)
      (B*n) n (X.j+X.j+X.j+(X.j+X.j+X.j)) X.P.u
      (B*(1+X.P.u+(X.j+X.j+X.j+(X.j+X.j+X.j))*t))) :
    Nonempty (Second π F X.P (eventCost b n X.h) (tagCost b n X.j X.h') l (B*n) n
      (B*(1+X.P.u+(X.j+X.j+X.j+(X.j+X.j+X.j))*t))) := by
  obtain ⟨Y⟩ := replicas X.R X.P hb hn hcap
  have hp' := (Nat.pow_le_pow_right (by decide : 0 < 2) (prime_bound hn X.jle)).trans hp
  exact Y.finish (fun _ => X.mult) hl (Nat.le_add_right _ _) (Nat.le_add_left _ _) hp'

#print axioms Source.second
end

/-! The full second word test holds at every allowed
length on a source from the first comparison. Both the density
and unary tag exponents are fixed before that length. -/
section
theorem next_test (b C K A L : ℕ) (hb : 1 ≤ b) :
    ∃ B N : ℕ, 1 ≤ B ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {p : ℕ} [Fact (Nat.Prime p)], 2^((6*C+5)*n) ≤ p →
    ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
      {r m l l' s : ℕ}, r ≤ 2^(A*n) → m ≤ A*n → l ≤ L*n → l+1 ≤ l' →
    ∀ {π : Vec r →+ G} {cover : Z →+ G} {F : ZMod p → ZMod p → G}
      {Q : Pair p → Prop} (X : Source π cover F Q n m s l' C K t),
    let v := 1+8*b
    Nonempty (Second π F X.P (eventCost v n X.h) (tagCost v n X.j X.h') l (B*n) n
      (B*(1+X.P.u+(X.j+X.j+X.j+(X.j+X.j+X.j))*t))) := by
  let D := allowance C K A L
  obtain ⟨B,N,hB,h⟩ := second_capacity b D hb
  refine ⟨B,N,hB,?_⟩
  intro n t hn ht ht' hnt p _ hp G Z _ _ _ r m l l' s hr hm hl hll π cover F Q X
  have h₀ : 1 ≤ n := by omega
  have hs : A ≤ D ∧ C ≤ D ∧ K ≤ D := by unfold D allowance;omega
  have h₁ := hr.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n hs.1))
  have h₂ := X.jle.trans (Nat.mul_le_mul_right n hs.2.1)
  have h₃ : X.P.u ≤ D*(1+X.j*t) := by
    exact X.P.rank.trans (Nat.mul_le_mul_right _ hs.2.2)
  have h₄ := allowance_bound (K:=K) h₀ hm X.jle X.kle X.ale hl
  exact X.second h₀ hll hp (by omega) (h hn ht ht' hnt h₁ h₂ h₃ h₄ π)

#print axioms next_test
end

end Cyclic.Orders.Joint.ScaledPair
end
