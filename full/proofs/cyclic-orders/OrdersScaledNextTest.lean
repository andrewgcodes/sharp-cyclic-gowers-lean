import OrdersScaledNextCapacity

/-! Retain the multipliers and the individual lists
as functions of the total. The reference word may be chosen
after the live triple and all the other words are known. -/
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
open NearFour.Exact
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D q L N B : ℕ}
variable {w : Formal (ZMod p)} {R : Charts π cover E j k}
open Drop (move)
open NearFour.Three (Enforce labels together)
variable {S : ZMod p → Prop} {M c' : ℕ} {t t' : Trio (ZMod p)}
    {o : ZMod p × ZMod p} {u v z : Formal (ZMod p)}
variable {e : ℕ} {P : Selection π F S q s c' L a c N B}


variable {V O H J : ℕ}

structure Second (π : Vec r →+ G) (F : ZMod p → ZMod p → G)
    (P : Selection π F S q s c' L a c N B) (h h' l O H J : ℕ) where
  X : Trio (ZMod p) → Prop
  pop : eps h ≤ pr X
  onRows : ∀ t, X t → on_rows P.T t
  i : ZMod p → ZMod p → Idx h'
  j : ZMod p → ZMod p → Idx h'
  k : ZMod p → ZMod p → Idx h'
  d : ZMod p → ℕ
  bound : ∀ v, d v ≤ J
  U : ∀ v, Fin (d v) → G
  mult : ZMod p → ℕ
  lo : ∀ v, 1 ≤ mult v
  hi : ∀ v, mult v ≤ 2^H
  ref : ZMod p → ZMod p → G
  result : ∀ t, X t → ∀ (u v z h : Formal (ZMod p)),
    u.Valid (i t.1) → v.Valid (j t.2.1) → z.Valid (k t.2.2) →
    u.length ≤ 2^l → v.length ≤ 2^l → z.length ≤ 2^l → h.length ≤ 2^l →
    u.eval P.Y = h.eval P.Y → v.eval P.Y = h.eval P.Y → z.eval P.Y = h.eval P.Y →
    NearBox π (2^O) (U (Drop.total t)) O
      (mult (Drop.total t) • (P.D • pay F t u v z - h.eval (ref (Drop.total t))))

theorem Replicas.finish (Q : Replicas R P b (M+5) O H J)
    (hm : ∀ x, P.T x → (R.live x).q ∣ P.D)
    (hl : l+1 ≤ L) (hA : six_cost n m j k l a ≤ M) (hT : N+1 ≤ M)
    (hp : 2^(bits n j+bits n j+1) ≤ p) :
    Nonempty (Second π F P (eventCost b n s) (tagCost b n j c') l O H J) := by
  obtain ⟨i,hi⟩ := tags P R Q.base Q.g Prod.fst
  obtain ⟨j,hj⟩ := tags P R Q.base Q.g Prod.snd
  obtain ⟨k,hk⟩ := tags P R Q.base Q.g (fun o => -(o.1+o.2))
  refine ⟨⟨Q.live,Q.pop,fun t ht => (Q.member t ht).1,i,j,k,
    Q.d,Q.rank,Q.U,Q.mult,Q.lo,Q.hi,fun v => trio (readout R P.D) (Q.ref v),?_⟩⟩
  intro t ht u v z h hu hv hz lu lv lz lh eu ev ez
  exact Q.run hm ht (hi _ _ hu) (hj _ _ hv) (hk _ _ hz) hl lu lv lz lh eu ev ez hA hT hp

#print axioms Replicas.finish

end Cyclic.Orders.Joint.ScaledPair
end
