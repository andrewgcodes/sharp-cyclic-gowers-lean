import OrdersDenomRelativePacket
import OrdersReturnNearFourMerge
import OrdersOrderedNearFour

/-! Relative fourth-order scalar opening, conditional on both the
real equality and the residual congruence. The packet centers and
the witness for a given word need not be chosen uniformly. -/
noncomputable section
namespace Cyclic.Orders.Relative
open NearFour (Vec BiAffine Lifts)
open NearFour.Exact (InBox)
open Opening
open scoped Classical
set_option autoImplicit false
variable {p n d s l r m D : ℕ} [NeZero p]

theorem open_packet (hn : 1 ≤ n) (hd : d ≤ 2^n) (hs : s ≤ 2^n) (hl : l ≤ 2^n) (hD : 1 ≤ D)
    (A : Vec d) (C : Vec s) (B : Fin s → Vec d) (P : BiAffine r m)
    (Q : Fin d → BiAffine r m) (R : Fin s → BiAffine r m) (G : Fin l → ZMod p) :
    ∃ (U : Vec (d+s+l)) (P' : BiAffine (r+m) (r+m)) (Q' : Fin (d+s+l) → BiAffine (r+m) (r+m)),
      d+s+l ≤ 2^(2*n+1) ∧ ∀ (x : Vec r) (y : Vec m) (ξ ν : ZMod p),
        Tube n D A C B P Q R x y ξ.val → InBox G n (ν-ξ) →
        ∀ (x' : Vec m) (y' : Vec r),
          Represents (2*n+1) U P' Q' (Fin.append x x') (Fin.append y' y) ν := by
  obtain ⟨U,P',Q',h⟩ := open_tube hd hD A C B P Q R
  exact ⟨padded U G,stack P',forms Q' l,packet_width hn hd hs hl,fun x y ξ ν ht hw =>
    (h x y ξ.val ht).pad (by omega) hw⟩

theorem open_stacked (hn : 1 ≤ n) (hd : d ≤ 2^n) (hs : s ≤ 2^n) (hl : l ≤ 2^n) (hD : 1 ≤ D)
    (A : Vec d) (C : Vec s) (B : Fin s → Vec d) (P : BiAffine r m)
    (Q : Fin d → BiAffine r m) (R : Fin s → BiAffine r m) (G : Fin l → ZMod p)
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec m} (hZ : Lifts n Z) (hY : Lifts n Y) :
    ∃ (v : ZMod p → Vec (r+m)) (U : Vec (d+s+l)) (P' : BiAffine (r+m) (r+m))
      (Q' : Fin (d+s+l) → BiAffine (r+m) (r+m)),
      Lifts (2*n+1) v ∧ d+s+l ≤ 2^(2*n+1) ∧
      ∀ a b (ξ ν : ZMod p), Tube n D A C B P Q R (Z a) (Y b) ξ.val →
        InBox G n (ν-ξ) → Represents (2*n+1) U P' Q' (v a) (v b) ν := by
  obtain ⟨U,P',Q',hsize,h⟩ := open_packet hn hd hs hl hD A C B P Q R G
  refine ⟨fun x => Fin.append (Z x) (Y x),U,P',Q',
    (NearFour.PairProof.join_lifts hZ hY).mono (by omega),hsize,?_⟩
  intro a b ξ ν ht hw
  exact h _ _ ξ ν ht hw (Y a) (Z b)

#print axioms open_tube
#print axioms open_packet
#print axioms open_stacked
end Cyclic.Orders.Relative
end
