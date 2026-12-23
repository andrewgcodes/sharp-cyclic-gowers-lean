import OrdersScaledFullParameters

/-! The two word tests use the same actual rows,
clock and original agreement set. All label and density
exponents are determined before the word budget. -/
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
open Response (Point)
open Response.Refine (Chosen)
variable {C K A t v J B : ℕ}


def sixRank (x : ℕ) := x+x+x+(x+x+x)

def SecondBound [Fact (Nat.Prime p)] {Q : Pair p → Prop} {L : ℕ}
    (X : Source π cover F Q n m n L C K t) (b l B : ℕ) :=
  Second π F X.P (eventCost (1+8*b) n X.h) (tagCost (1+8*b) n X.j X.h') l (B*n) n
    (B*(1+X.P.u+sixRank X.j*t))

theorem both (b A : ℕ) (hb : 1 ≤ b) :
    ∃ J C : ℕ, 1 ≤ J ∧ 1 ≤ C ∧ ∀ L : ℕ, ∃ K B N : ℕ, 1 ≤ K ∧ 1 ≤ B ∧
    ∀ {v t : ℕ}, N ≤ v → 2 ≤ t → t ≤ v → J*(2*v) ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
      {r m l : ℕ}, r ≤ 2^(A*v) → m ≤ A*v → l ≤ L*v →
    ∀ (π : Vec r →+ G) (cover : Z →+ G), Function.Surjective cover →
    ∀ (D : Point (ZMod p) → Prop) (i : Fin 3) (f : ZMod p → ZMod p → G),
      eps v ≤ pr D → Chosen π m D i f →
      ∃ (X : Extension π (2*v) (J*(2*v)) m D i f)
        (Y : Source π cover (unrow X.g) X.S (J*(2*v)) m (J*(2*v)) (l+1) C K t),
        Nonempty (SecondBound Y b l B) := by
  obtain ⟨J,C,hJ,hC,h⟩ := from_chosen b A hb
  refine ⟨J,C,hJ,hC,fun L => ?_⟩
  obtain ⟨K,N₁,hK,h₁⟩ := h (L+1)
  obtain ⟨B,N₂,hB,h₂⟩ := next_test b C K A L hb
  refine ⟨K,B,max N₁ N₂,hK,hB,?_⟩
  intro v t hn ht ht' hnt
  obtain ⟨H,hH⟩ := h₁ (by omega) ht ht' hnt
  let n := J*(2*v)
  have hv : v ≤ n := (show v ≤ 2*v by omega).trans (Nat.le_mul_of_pos_left _ hJ)
  refine ⟨max H (2^((6*C+5)*n)),?_⟩
  intro p _ hp G Z _ _ _ r m l hr hm hl π cover hc D i f hD hf
  have hL : l+1 ≤ (L+1)*v := by rw [add_mul,one_mul];omega
  obtain ⟨X,⟨Y⟩⟩ := hH (by omega) hr hm hL π cover hc D i f hD hf
  have hA := Nat.mul_le_mul_left A hv
  have hr' := hr.trans (Nat.pow_le_pow_right (by decide) hA)
  exact ⟨X,Y,h₂ (by omega : N₂ ≤ n) ht (ht'.trans hv) hnt (le_of_max_le_right hp)
    hr' (hm.trans hA) (hl.trans (Nat.mul_le_mul_left L hv)) le_rfl Y⟩

#print axioms both

end Cyclic.Orders.Joint.ScaledPair
end
