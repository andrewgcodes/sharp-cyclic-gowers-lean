import OrdersPrivatePacked

/-! Both orientations at the same sampled point. The plane
and its transpose share the measured columns. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
namespace Plane
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s d n m h b k l t o B K L w : ℕ}
  [Fact (Nat.Prime p)] {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

def Both (M : Plane p r s d n A q) (x y : ZMod p) (b k l t : ℕ)
    (σ : Seed p m h) (U : Fin w → V) (L : ℕ) :=
  M.CoversWords x b k l t σ U L ∧ M.transpose.CoversWords y b k l t σ U L

lemma Both.extend {M : Plane p r s d n A q} {x y : ZMod p} {σ : Seed p m h}
    {U : Fin w → V} {W : Fin K → V} (hc : Both M x y b k l t σ U L)
    (hw : Includes W U) : Both M x y b k l t σ W L :=
  ⟨hc.1.extend hw,hc.2.extend hw⟩

theorem either_order (M : Plane p r s d n A q) (x y : ZMod p) (σ : Seed p m h) (B K : ℕ)
    (hK : 2 ≤ K) (hB : b+k+l+o+t+3+2*n ≤ B*K) (hh : h ≤ 2^o) (hd : d ≤ L)
    (hr : width B n n L h + 1 ≤ (2^K)^3) :
    ∃ U : Fin (6*width B n n L h) → V, M.Both x y b k l t σ U (8*K) := by
  obtain ⟨P,hP⟩ := M.packed (b:=b) (k:=k) (l:=l) (t:=t) x σ B K hK hB hh hd hr
  obtain ⟨Q,hQ⟩ := M.transpose.packed (b:=b) (k:=k) (l:=l) (t:=t) y σ B K hK hB hh hd hr
  obtain ⟨U,hU⟩ := pad (Fin.append P Q) (m:=6*width B n n L h) (by omega)
  exact ⟨U,hP.extend (hU.trans (includes_left _ _)),hQ.extend (hU.trans (includes_right _ _))⟩

#print axioms either_order
end Plane
end Cyclic.Orders.Joint.Menu
end
