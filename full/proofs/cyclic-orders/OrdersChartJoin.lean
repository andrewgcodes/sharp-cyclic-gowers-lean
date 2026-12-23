import OrdersChartProjection
import OrdersReturnNearFourMerge
import OrdersGowersNearFourPredict

/-! Stack the tests for two different roles without enlarging
the alphabet. Only the implication for zero words is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open NearFour (Vec Lifts)
open NearFour.PairProof (front back join_lifts)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s n l : ℕ} {X : ZMod p → Vec r} {Y : ZMod p → Vec s}

theorem Pairs.push (q : Pairs p) {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (A : U →+ V) (f : ZMod p → U) (g : ZMod p → V)
    (hg : ∀ x, A (f x) = g x) (hf : q.value f = 0) : q.value g = 0 := by
  have h := congrArg A hf
  simpa only [Pairs.value,map_sum,map_zsmul,map_sub,map_zero,hg] using h

theorem join_zero (q : Pairs p)
    (h : q.value (fun x => Fin.append (X x) (Y x)) = 0) :
    q.value X = 0 ∧ q.value Y = 0 :=
  ⟨q.push (front r s).toAddMonoidHom _ X (fun _ => NearFour.PairProof.front_append ..) h,
   q.push (back r s).toAddMonoidHom _ Y (fun _ => NearFour.PairProof.back_append ..) h⟩

def Tests (p n : ℕ) (Q : Pairs p → Prop) :=
  ∃ d : ℕ, ∃ Z : ZMod p → Vec d, Lifts n Z ∧ ∀ q, q.value Z = 0 → Q q

theorem Tests.and [NeZero p] {Q R : Pairs p → Prop} (h : Tests p n Q) (h' : Tests p l R) :
    Tests p (n+l) (fun q => Q q ∧ R q) := by
  obtain ⟨r,X,hx,ha⟩ := h
  obtain ⟨s,Y,hy,hb⟩ := h'
  refine ⟨_,_,join_lifts hx hy,?_⟩
  intro q he
  obtain ⟨u,v⟩ := join_zero q (X:=X) (Y:=Y) he
  exact ⟨ha _ u,hb _ v⟩

variable {Q R : Pairs p → Prop}

theorem Tests.mono (h : Tests p n Q) (h' : ∀ q, Q q → R q) : Tests p n R := by
  obtain ⟨d,Z,hz,ha⟩ := h
  exact ⟨d,Z,hz,fun q he => h' q (ha _ he)⟩

#print axioms Tests.and
end Cyclic.Orders.Joint.Response
end
