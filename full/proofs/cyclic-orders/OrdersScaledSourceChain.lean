import OrdersScaledSourceBudget

/-! The original total ordered table and its prescribed
agreement set already suffice. Only the partner sampling
uses a restricted row domain. -/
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
open NearFour (StableGrid)
variable {E : Table π n m F} {D q L N B : ℕ}

section
theorem from_chain (b A : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, ∃ K N : ℕ, 1 ≤ K ∧
    ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
      {r m l s : ℕ}, r ≤ 2^(A*n) → m ≤ A*n → l ≤ L*n → 1 ≤ s → s ≤ n →
    ∀ (π : Vec r →+ G) (cover : Z →+ G), Function.Surjective cover →
    ∀ (g : Row 2 (ZMod p) G) (Q : Pair p → Prop),
      Coefficients.chain (rangeBalls π m) 2 n g → eps s ≤ pr Q →
      Nonempty (Source π cover (unrow g) Q n m s l C K t) := by
  obtain ⟨D,hD,hcharts⟩ := charts A
  let V := A + 2 + D + 10*(1+D)
  have hv : 1 ≤ V := by unfold V;omega
  obtain ⟨R,hR,h⟩ := first_uniform b V hb hv
  let u := 1+8*b
  refine ⟨entry u V R,by unfold entry;omega,fun L => ?_⟩
  obtain ⟨K,N,hK,htest⟩ := h L
  refine ⟨K,N,hK,?_⟩
  intro n t hn ht htn hnt
  have hp : 2 ≤ n := ht.trans htn
  obtain ⟨H₁,h₁⟩ := hcharts n hp
  obtain ⟨H₂,h₂⟩ := htest hn ht htn hnt
  refine ⟨max H₁ H₂,?_⟩
  intro p _ hH G Z _ _ _ r m l s hr hm hl hs hs' π cover hc g Q hg hQ
  obtain ⟨E⟩ := table hg
  obtain ⟨X⟩ := h₁ (by omega) hr π cover hc E
  obtain ⟨q,hq,hq',hS⟩ := X.freeze hs hQ
  let j := 10*(n+D*n)
  let k := m+n+1+D*n+j
  have hj : j ≤ k := by unfold k;omega
  have hk : k ≤ V*n := by
    unfold V k j
    rw [add_mul,add_mul,add_mul,mul_assoc 10,add_mul 1,one_mul]
    omega
  have hr' : r ≤ 2^(V*n) :=
    hr.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n (by unfold V;omega)))
  obtain ⟨Y⟩ := h₂ (by omega) hr' (by unfold k;omega) hj hk hl
    X hS hq hq' (fun x hx => hx.2)
  obtain ⟨h₀,h₃,h₄,h₅,h₆⟩ := source_bounds (u:=u) (R:=R) (by omega) (hj.trans hk) hs'
  exact ⟨⟨E,j,k,X,hj.trans (hk.trans h₀),hk.trans h₀,q,_,_,_,_,Y,h₃,h₄,h₅,h₆⟩⟩

#print axioms from_chain
end

end Cyclic.Orders.Joint.ScaledPair
end
