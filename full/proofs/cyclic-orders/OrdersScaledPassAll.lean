import OrdersScaledReplicaCombine

/-! One replica compares the shifted pay with a fixed
reference at its total, and restores the unshifted pay by
adding the common box. -/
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
variable {ref : ZMod p → Trio (ZMod p)} {g : Fin b → ZMod p × ZMod p}
    {h : Formal (ZMod p)}
    {P : Selection π F S q s c' L a c N B}

section
def sixCols (R : Charts π cover E j k) (ref : ZMod p → Trio (ZMod p)) (t : Trio (ZMod p)) :=
  Fin.append (three R t) (three R (ref (Drop.total t)))

def bill (P : Selection π F S q s c' L a c N B) (R : Charts π cover E j k)
    (ref : ZMod p → Trio (ZMod p)) (t : Trio (ZMod p)) (u v z h : Formal (ZMod p)) :=
  P.D • pay F t u v z - h.eval (trio (readout R P.D) (ref (Drop.total t)))

lemma horizontal (P : Selection π F S q s c' L a c N B) (he : u.eval P.Y = v.eval P.Y) :
    u.eval id = v.eval id := by
  apply sub_eq_zero.mp
  rw [← Formal.eval_sub]
  exact P.clock _ (by rw [Formal.eval_sub,he,sub_self])

theorem charge_shift
    (hbase : on_rows P.T t') (hm : on_rows P.T (move t' o))
    (hh : label E t' = label E (move t' o)) (he : unary E o t = unary E o t')
    (hu : common_shift E P t' o u) (hv : common_shift E P t' o v) (hz : common_shift E P t' o z)
    (vu : live R t.1 o.1 u) (vv : live R t.2.1 o.2 v)
    (vz : live R t.2.2 (-(o.1+o.2)) z)
    (hl : l+1 ≤ L) (lu : u.length ≤ 2^l) (lv : v.length ≤ 2^l)
    (lz : z.length ≤ 2^l) (lh : h.length ≤ 2^l)
    (eu : u.eval P.Y = h.eval P.Y) (ev : v.eval P.Y = h.eval P.Y)
    (ez : z.eval P.Y = h.eval P.Y)
    (hA : six_cost n m j k l a ≤ M) (hT : N+1 ≤ M)
    (hp : 2^(bits n j+bits n j+1) ≤ p)
    (hR : Compatible R P.D (move t o)) (hR' : Compatible R P.D (ref (Drop.total t)))
    (hc : label E (move t o) = label E (ref (Drop.total t)))
    (hs : Drop.total t = Drop.total (ref (Drop.total t))) :
    ∃ x y, IBox (M+5) (sixCols R ref (move t o)) x ∧ IBox (M+5) P.U y ∧
      Close π (2^(M+5)) (bill P R ref t u v z h-(x+y)) := by
  have hN : a+(l+(m+n+1)+1) ≤ M := by unfold six_cost at hA;omega
  have hch := change_triple P hbase hm hh he hu hv hz vu.2 vv.2 vz.2 hl lu lv lz
    (ev.trans eu.symm) (ez.trans eu.symm) hN hT
  have hb := six hR hR' P.hi hp ((Drop.move_total t o).trans hs) hc vu.1 vv.1 vz.1
    lu lv lz lh (horizontal P eu) (horizontal P ev) (horizontal P ez)
  have hle : six_cost n m j k l a ≤ M+4 := by omega
  have hx := (hb.weaken hle hle).split hch
  rw [smul_sub] at hx
  rw [show ∀ x y z : G, x-y+(z-x) = z-y from fun x y z => by abel] at hx
  unfold sixCols
  rw [Drop.move_total]
  exact hx

#print axioms charge_shift
end

/-! The value presented to every replica is the same.
Apply the sampled capacity estimate only after establishing
all inclusions with that common value. -/
section
theorem charge_all {B' : ℕ} {V : Fin d → G}
    (hpass : Pass π (M+5) B' (sixCols R ref) P.U V D (fun i => move t (g i)))
    (hbase : on_rows P.T t') (hm : ∀ i, on_rows P.T (move t' (g i)))
    (hh : ∀ i, label E t' = label E (move t' (g i)))
    (he : ∀ i, unary E (g i) t = unary E (g i) t')
    (hu : Checks R P t' g Prod.fst t.1 u) (hv : Checks R P t' g Prod.snd t.2.1 v)
    (hz : Checks R P t' g (fun o => -(o.1+o.2)) t.2.2 z)
    (hl : l+1 ≤ L) (lu : u.length ≤ 2^l) (lv : v.length ≤ 2^l)
    (lz : z.length ≤ 2^l) (lh : h.length ≤ 2^l)
    (eu : u.eval P.Y = h.eval P.Y) (ev : v.eval P.Y = h.eval P.Y)
    (ez : z.eval P.Y = h.eval P.Y)
    (hA : six_cost n m j k l a ≤ M) (hT : N+1 ≤ M)
    (hp : 2^(bits n j+bits n j+1) ≤ p)
    (hR : ∀ i, Compatible R P.D (move t (g i))) (hR' : Compatible R P.D (ref (Drop.total t)))
    (hc : ∀ i, label E (move t (g i)) = label E (ref (Drop.total t)))
    (hs : Drop.total t = Drop.total (ref (Drop.total t))) :
    NearBox π (2^B') V B' (D • bill P R ref t u v z h) := by
  apply hpass
  intro i
  exact charge_shift hbase (hm i) (hh i) (he i)
    (hu.2 i).2 (hv.2 i).2 (hz.2 i).2 (hu.2 i).1 (hv.2 i).1 (hz.2 i).1
    hl lu lv lz lh eu ev ez hA hT hp (hR i) hR' (hc i) hs

#print axioms charge_all
end

end Cyclic.Orders.Joint.ScaledPair
end
