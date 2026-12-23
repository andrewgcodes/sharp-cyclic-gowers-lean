import OrdersScaledFixColor

/-! Each total keeps its own list and multiplier.
The sampling conditions on the triple, the chosen reference
and the shifted copies are retained for later word comparisons. -/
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
variable {P : Selection π F S q s c' L a c N B}

section
def eventCost (b n s : ℕ) := (2*b+3)*(s+(s+s)+(n+n)) + (n+(n+n))*b

structure Replicas (R : Charts π cover E j k) (P : Selection π F S q s c' L a c N B)
    (b V O H J : ℕ) where
  cut : Idx n × Idx n
  ref : ZMod p → Trio (ZMod p)
  chosen : ∀ x, picked E P.T cut x →
    picked E P.T cut (ref (Drop.total x)) ∧ Drop.total x = Drop.total (ref (Drop.total x))
  base : Trio (ZMod p)
  g : Fin b → ZMod p × ZMod p
  d : ZMod p → ℕ
  rank : ∀ v, d v ≤ J
  U : ∀ v, Fin (d v) → G
  mult : ZMod p → ℕ
  lo : ∀ v, 1 ≤ mult v
  hi : ∀ v, mult v ≤ 2^H
  live : Trio (ZMod p) → Prop
  pop : eps (eventCost b n s) ≤ pr live
  has : live base
  member : ∀ x, live x → picked E P.T cut x
  shifted : ∀ x, live x → ∀ i, picked E P.T cut (move x (g i))
  same : ∀ x, live x → ∀ i, unary E (g i) x = unary E (g i) base
  pass : ∀ x, live x → Pass π V O (sixCols R ref) P.U (U (Drop.total x)) (mult (Drop.total x))
    (fun i => move x (g i))

theorem replicas {V O H J : ℕ} (R : Charts π cover E j k)
    (P : Selection π F S q s c' L a c N B) (hb : 0 < b) (hn : 1 ≤ n)
    (hcap : Family π b V O H (j+j+j+(j+j+j)) P.u J) :
    Nonempty (Replicas R P b V O H J) := by
  obtain ⟨i,hi⟩ := pick E P.mass
  obtain ⟨f,hf⟩ := references E P.T i
  obtain ⟨d,U,D,g,Q,hd,hD,hD',hQ,hg⟩ := freeze_shifts hb hcap
    (by omega : 1 ≤ s+(s+s)+(n+n)) (picked E P.T i) hi (sixCols R f) P.U
  obtain ⟨x,hx,he⟩ := lock E hQ g
  exact ⟨⟨i,f,hf,x,g,d,hd,U,D,hD,hD',_,he,⟨hx,fun _ => rfl⟩,
    fun y hy => (hg y hy.1).1,fun y hy => (hg y hy.1).2.1,fun _ hy => hy.2,
    fun y hy => (hg y hy.1).2.2⟩⟩

#print axioms replicas
end

/-! Apply the common-value comparison with actual
admissible reference triples and the same palette labels.
The first denominator has been cleared on every participating row. -/
section
variable {V O H J : ℕ} {h : Formal (ZMod p)}

lemma compat (hm : ∀ x, P.T x → (R.live x).q ∣ P.D) (ht : on_rows P.T t) :
    Compatible R P.D t := ⟨hm _ ht.1,hm _ ht.2.1,hm _ ht.2.2⟩

theorem Replicas.run (Q : Replicas R P b (M+5) O H J)
    (hm : ∀ x, P.T x → (R.live x).q ∣ P.D)
    (ht : Q.live t)
    (hu : Checks R P Q.base Q.g Prod.fst t.1 u)
    (hv : Checks R P Q.base Q.g Prod.snd t.2.1 v)
    (hz : Checks R P Q.base Q.g (fun o => -(o.1+o.2)) t.2.2 z)
    (hl : l+1 ≤ L) (lu : u.length ≤ 2^l) (lv : v.length ≤ 2^l)
    (lz : z.length ≤ 2^l) (lh : h.length ≤ 2^l)
    (eu : u.eval P.Y = h.eval P.Y) (ev : v.eval P.Y = h.eval P.Y)
    (ez : z.eval P.Y = h.eval P.Y)
    (hA : six_cost n m j k l a ≤ M) (hT : N+1 ≤ M)
    (hp : 2^(bits n j+bits n j+1) ≤ p) :
    NearBox π (2^O) (Q.U (Drop.total t)) O
      (Q.mult (Drop.total t) • bill P R Q.ref t u v z h) := by
  obtain ⟨hf,he⟩ := Q.chosen _ (Q.member _ ht)
  have hx := Q.member _ Q.has
  have hs := Q.shifted _ Q.has
  have hg := Q.shifted _ ht
  exact charge_all (Q.pass _ ht) hx.1 (fun i => (hs i).1)
    (fun i => hx.2.trans (hs i).2.symm) (Q.same _ ht) hu hv hz
    hl lu lv lz lh eu ev ez hA hT hp (fun i => compat hm (hg i).1)
    (compat hm hf.1) (fun i => (hg i).2.trans hf.2.symm) he

#print axioms Replicas.run
end

end Cyclic.Orders.Joint.ScaledPair
end
