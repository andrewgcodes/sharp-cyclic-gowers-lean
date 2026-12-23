import OrdersTrimPacketVariation

/-! Express a four-point discrepancy as a written pair
word with full support on the four given inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Menu (eval cost)
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Alternating
variable {p d m n : ℕ} {V : Type} [AddCommGroup V]
  {D : ZMod p → Prop} {u : Point (ZMod p)}


def word (u : Point (ZMod p)) : Pairs p :=
  ⟨![u.1,u.2.1,u.1,u.1,u.1], ![u.2.2,u.1+u.2.1-u.2.2,u.1,u.1,u.1], ![1,1,0,0,0]⟩

theorem value (u : Point (ZMod p)) (f : ZMod p → V) :
    (word u).value f = alt4 f u := by
  simp [word,Pairs.value,alt4,Fin.sum_univ_succ]
  abel

theorem slots (u : Point (ZMod p)) (f : ZMod p → V) :
    Slots (word u).ends (word u).weights f = alt4 f u :=
  ((word u).evaluation f).trans (value u f)

theorem supported (hu : Quad D u) : ∀ i, D ((word u).ends i) := by
  rw [Pairs.on_all]
  obtain ⟨hx,hy,hz,ht⟩ := hu
  intro i
  fin_cases i <;> constructor <;> first | exact hx | exact hy | exact hz | exact ht

theorem length (u : Point (ZMod p)) : cost (word u).weights ≤ 2^2 := by
  rw [cost,Fin.sum_univ_add (a:=5) (b:=5)]
  simp only [Pairs.weights,Fin.append_left,Fin.append_right,Pi.neg_apply,Int.natAbs_neg]
  simp [word,Fin.sum_univ_succ]

theorem zero {D : ZMod p → Prop} {f : ZMod p → V} (hf : Freiman D f) (hu : Quad D u) :
    alt4 f u = 0 := by
  have h := hf _ _ _ _ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 (by abel)
  rw [alt4,h,add_sub_cancel_left,sub_self]

#print axioms slots
#print axioms length
end Alternating
end Cyclic.Orders.Joint.Response
end
