import OrdersScaledRowsTable

/-! Pad the private character lists before sampling,
retaining each original denominator and its joint tag. This
makes the dimension of every private box the same. -/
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


variable {φ : ZMod p → G}

structure Fit (π : Vec r →+ G) (cover : Z →+ G) (φ : ZMod p → G) (n m : ℕ) where
  q : ℕ
  Y : ZMod p → Vec n
  L : Vec n →ₗ[ℝ] Z
  u : ZMod p → Idx n
  T : Idx n → G
  lo : 1 ≤ q
  hi : q ≤ 2^n
  lift : Lifts n Y
  ok : ∀ x, Close π (2^m) (q • φ x - cover (L (Y x)) - T (u x))

theorem Global.pad (g : Global π cover φ n m) : Nonempty (Fit π cover φ n m) := by
  obtain ⟨Y,hY,L,hL⟩ := g.lift.pad g.lift.size le_rfl
  refine ⟨⟨g.q,Y,g.L.comp L,g.u,g.T,g.lo,g.hi,hY,?_⟩⟩
  intro x
  rw [LinearMap.comp_apply,hL]
  exact g.ok x

def Fit.box (g : Fit π cover φ n m) : Fin n → G := fun i => cover (g.L (Pi.single i 1))

theorem Fit.word [Fact (Nat.Prime p)] (g : Fit π cover φ n m) {w : Formal (ZMod p)}
    (hw : w.length ≤ 2^l) (ht : w.Valid g.u) (he : w.eval id = 0) :
    NearBox π (2^(l+(m+1))) g.box (l+n+1) (g.q • w.eval φ) :=
  Global.word (⟨g.q,n,g.Y,g.L,g.u,g.T,g.lo,g.hi,g.lift,g.ok⟩ : Global π cover φ n m) hw ht he

structure Charts (π : Vec r →+ G) (cover : Z →+ G)
    (E : Table π n m F) (j k : ℕ) where
  live : ∀ x, Fit π cover (F x) j k
  proto : ∀ i, Fit π cover (E.P i) j k

theorem charts (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
        {r m : ℕ}, r ≤ 2^(A*n) →
      ∀ (π : Vec r →+ G) (cover : Z →+ G), Function.Surjective cover →
      ∀ {F : ZMod p → ZMod p → G} (E : Table π n m F),
        Nonempty (Charts π cover E (10*(n+C*n)) ((m+n+1+C*n)+10*(n+C*n))) := by
  obtain ⟨C,hC,h⟩ := global_lift A
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp G Z _ _ _ r m hr π cover hc F E
  have fit (φ : ZMod p → G) (he : Palette n (rangeBalls π m) φ) :=
    (Classical.choice (hR hp hr π cover hc φ he)).pad
  exact ⟨⟨fun x => Classical.choice (fit _ (E.row x)),fun i => Classical.choice (fit _ (E.proto i))⟩⟩

#print axioms Fit.word
#print axioms charts

end Cyclic.Orders.Joint.ScaledPair
end
