import OrdersScaledSourceChain

/-! Start directly from the retained triples and their
scaled pair. The original agreement is kept by the extension,
and any further row restriction still pulls back to triples. -/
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


open Response (Point)
open Response.Refine (Chosen)

theorem from_chosen (b A : ℕ) (hb : 1 ≤ b) :
    ∃ J C : ℕ, 1 ≤ J ∧ 1 ≤ C ∧ ∀ L : ℕ, ∃ K N : ℕ, 1 ≤ K ∧
    ∀ {v t : ℕ}, N ≤ v → 2 ≤ t → t ≤ v → J*(2*v) ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
      {r m l : ℕ}, r ≤ 2^(A*v) → m ≤ A*v → l ≤ L*v →
    ∀ (π : Vec r →+ G) (cover : Z →+ G), Function.Surjective cover →
    ∀ (D : Point (ZMod p) → Prop) (i : Fin 3) (f : ZMod p → ZMod p → G),
      eps v ≤ pr D → Chosen π m D i f →
      ∃ X : Extension π (2*v) (J*(2*v)) m D i f,
        Nonempty (Source π cover (unrow X.g) X.S (J*(2*v)) m (J*(2*v)) l C K t) := by
  obtain ⟨J,hJ,hfit⟩ := total
  obtain ⟨C,hC,h⟩ := from_chain b A hb
  refine ⟨J,C,hJ,hC,fun L => ?_⟩
  obtain ⟨K,N,hK,hN⟩ := h L
  refine ⟨K,N,hK,?_⟩
  intro v t hv ht ht' hb'
  have hn : v ≤ J*(2*v) := (show v ≤ 2*v by omega).trans (Nat.le_mul_of_pos_left _ hJ)
  obtain ⟨H,hH⟩ := hN (hv.trans hn) ht (ht'.trans hn) hb'
  refine ⟨H,?_⟩
  intro p _ hp G Z _ _ _ r m l hr hm hl π cover hc D i f hD hf
  obtain ⟨g,Q,hg,_,hQ,hg'⟩ := hfit (by omega : 1 ≤ v) hD hf
  have hA := Nat.mul_le_mul_left A hn
  refine ⟨⟨g,Q,hg,hQ,hg'⟩,?_⟩
  exact hH hp (hr.trans (Nat.pow_le_pow_right (by decide) hA)) (hm.trans hA)
    (hl.trans (Nat.mul_le_mul_left L hn)) (by omega) le_rfl π cover hc g Q hg hQ

#print axioms from_chosen

end Cyclic.Orders.Joint.ScaledPair
end
