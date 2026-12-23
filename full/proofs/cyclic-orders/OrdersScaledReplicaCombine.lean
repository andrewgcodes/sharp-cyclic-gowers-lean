import OrdersScaledShiftMove

/-! The tags of the frozen base are shared by all
three live positions, including the unchanged argument.
Their number is independent of the word length. -/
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

section
def live (R : Charts π cover E j k) (x h : ZMod p) (w : Formal (ZMod p)) :=
  w.Valid (R.live (x+h)).u ∧ w.Valid (E.tag x h)

def paidTag (n c : ℕ) := c+(c+n)
def sharedTag (n c : ℕ) := paidTag n c + (paidTag n c +
    (paidTag n c + ((n+n)+(n+n))))

variable (P : Selection π F S q s c' L a c N B)

lemma pay_tag (E : Table π n m F) (x h : ZMod p) :
    Enforce (paidTag n c') (Shared E P x h) :=
  (labels (P.colors x)).and ((labels (P.colors (x+h))).and (labels (E.tag x h)))

lemma def_tag (E : Table π n m F) (t : Trio (ZMod p)) :
    Enforce (n+n) (fun w => w.Valid (defs E t)) := by
  refine NearFour.Three.encode ?_ (defs E t) _ (fun _ h => h)
  rw [Fintype.card_prod,Fintype.card_fin,pow_add]

lemma joint_tag (E : Table π n m F) (t : Trio (ZMod p)) (o : ZMod p × ZMod p) :
    Enforce (sharedTag n c') (common_shift E P t o) :=
  (pay_tag P E t.1 o.1).and ((pay_tag P E t.2.1 o.2).and
    ((pay_tag P E t.2.2 (-(o.1+o.2))).and ((def_tag E t).and (def_tag E (move t o)))))

#print axioms joint_tag
end

/-! Use an independent unary tag for each slot.
Every frozen shift and every needed change of argument
is then valid simultaneously. -/
section
variable (P : Selection π F S q s c' L a c N B)
    (R : Charts π cover E j k)

def tagCost (b n j c : ℕ) := c + ((j+n)+sharedTag n c)*b

def Checks (R : Charts π cover E j k) (P : Selection π F S q s c' L a c N B)
    (t : Trio (ZMod p)) (g : Fin b → ZMod p × ZMod p)
    (f : ZMod p × ZMod p → ZMod p) (x : ZMod p) (w : Formal (ZMod p)) :=
  w.Valid (P.colors x) ∧ ∀ i, live R x (f (g i)) w ∧ common_shift E P t (g i) w

theorem tags (t : Trio (ZMod p)) (g : Fin b → ZMod p × ZMod p)
    (f : ZMod p × ZMod p → ZMod p) :
    ∃ y : ZMod p → ZMod p → Idx (tagCost b n j c'), ∀ x (w : Formal (ZMod p)),
      w.Valid (y x) → Checks R P t g f x w := by
  have he (x) : Enforce (tagCost b n j c') (Checks R P t g f x) := by
    refine (labels (P.colors x)).and (together (n:=(j+n)+sharedTag n c') ?_)
    intro i
    exact ((labels (R.live (x+f (g i))).u).and (labels (E.tag x (f (g i))))).and
      (joint_tag P E t (g i))
  unfold Enforce at he
  choose y hy using he
  exact ⟨y,hy⟩

#print axioms tags
end

end Cyclic.Orders.Joint.ScaledPair
end
