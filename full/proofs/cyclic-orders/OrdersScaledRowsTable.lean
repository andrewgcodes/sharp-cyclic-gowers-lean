import OrdersScaledTestTotals
import OrdersOrderedNearFourBasic
import OrdersReturnNearFourFirst

/-! The two-dimensional chain supplies a private
one-dimensional palette on each original row and on each
prototype, as well as a joint defect tag. -/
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


def unrow (g : Row 2 (ZMod p) G) (a x : ZMod p) := g ((pack p).symm (a,x))

def one (g : Row 1 (ZMod p) G) (x : ZMod p) := g (Fin.cons x Fin.elim0)

lemma one_palette {g : Row 1 (ZMod p) G}
    (h : Coefficients.chain (rangeBalls π m) 1 n g) :
    Palette n (rangeBalls π m) (one g) := by
  rw [Coefficients.chain,PrefixOK] at h
  obtain ⟨P,_,hp⟩ := h.2
  refine ⟨fun i => P i Fin.elim0,fun x y => ?_⟩
  obtain ⟨i,hi⟩ := hp x y
  exact ⟨i,hi⟩

structure Table (π : Vec r →+ G) (n m : ℕ) (F : ZMod p → ZMod p → G) where
  P : Idx n → ZMod p → G
  key : ZMod p → ZMod p → Idx n
  row : ∀ t, Palette n (rangeBalls π m) (F t)
  proto : ∀ i, Palette n (rangeBalls π m) (P i)
  defect : ∀ x y, ∃ (u : ZMod p → Idx n) (c : Idx n → G),
    ∀ z, Close π (2^(m+n)) (F x z + F y z - F (x+y) z - P (key x y) z - c (u z))

theorem table {g : Row 2 (ZMod p) G} (h : Coefficients.chain (rangeBalls π m) 2 n g) :
    Nonempty (Table π n m (unrow g)) := by
  rw [Coefficients.chain,PrefixOK] at h
  obtain ⟨P,hP,hk⟩ := h.2
  choose key hkey using hk
  have hrow (a) : one (slice g a) = unrow g a := by
    funext x
    change g (Fin.cons a (Fin.cons x Fin.elim0)) = g ((pack p).symm (a,x))
    apply congrArg g
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨fun i => one (P i),key,fun t => (hrow t) ▸ one_palette (h.1 t),
    fun i => one_palette (hP i),?_⟩⟩
  intro x y
  have hxy := hkey x y
  rw [PrefixErr] at hxy
  obtain ⟨U,hU⟩ := hxy
  choose u hu using hU
  refine ⟨u,fun i => U i Fin.elim0,fun z => ?_⟩
  rw [← hrow,← hrow,← hrow]
  exact from_palette (hu z)

#print axioms one_palette
#print axioms table

end Cyclic.Orders.Joint.ScaledPair
end
