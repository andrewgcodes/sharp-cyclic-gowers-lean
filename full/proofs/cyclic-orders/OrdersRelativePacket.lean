import OrdersCoefficientsRelative
import OrdersGowersRelative
import OrdersDenomRelative

/-! Two independent conclusions for relative fourth-order packets.
The hereditary estimates are unconditional. Once the two equations
of Tube hold on a retained domain, the squared mass there is read by
a single full first-slot functional. No choice of an atom is used. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset Gowers
open NearFour (Vec BiAffine Lifts)
open NearFour.Exact (InBox Congruent)
open scoped Classical BigOperators
set_option autoImplicit false

theorem tube_mass {p d s l n r m D : ℕ} [NeZero p]
    (hn : 1 ≤ n) (hd : d ≤ 2^n) (hs : s ≤ 2^n) (hl : l ≤ 2^n) (hD : 1 ≤ D)
    (A : Vec d) (C : Vec s) (B : Fin s → Vec d) (P : BiAffine r m)
    (Q : Fin d → BiAffine r m) (R : Fin s → BiAffine r m) (G : Fin l → ZMod p)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec m) (hZ : Lifts n Z) (hY : Lifts n Y)
    (γ : Fin (r+m) → ZMod p) (i : Fin (r+m)) (hi : γ i = 1)
    (hc : ∀ x, Congruent γ x (Fin.append (Z x) (Y x)))
    (f : ZMod p → ℂ) {η : ℝ} {S : Finset (ZMod p)} {E : ZMod p × ZMod p → Prop}
    {ξ : ZMod p × ZMod p → ZMod p}
    (hS : ∀ a ∈ S, InBox G n a)
    (h : ∀ z, E z → η ≤ ∑ a ∈ S, ‖hat (delta z.1 (delta z.2 f)) (ξ z+a)‖^2)
    (ht : ∀ z, E z → Tube n D A C B P Q R (Z z.1) (Y z.2) (ξ z).val) :
    ∃ (v : ZMod p → Vec (r+m)) (U : Vec (d+s+l)) (P' : BiAffine (r+m) (r+m))
      (Q' : Fin (d+s+l) → BiAffine (r+m) (r+m)),
      Lifts (2*n+1) v ∧ (∀ x, Congruent γ x (v x)) ∧
      ∀ z, E z → η ≤ fourierMass (delta z.1 (delta z.2 f))
        (Tracks γ (frequencies p (rounded U)) (2^(4*n+3))
          (form i (rounded U) P' Q' (v z.1) (v z.2))) := by
  obtain ⟨U,P',Q',hsize,H⟩ := open_packet hn hd hs hl hD A C B P Q R G
  let v := fun x => Fin.append (Z x) (Y x)
  refine ⟨v,U,P',Q',(NearFour.PairProof.join_lifts hZ hY).mono (by omega),hc,?_⟩
  rw [show 4*n+3 = 2*(2*n+1)+1 by omega]
  apply packet_mass hsize hi U P' Q' v f h
  intro z hz a ha
  exact H _ _ (ξ z) (ξ z+a) (ht z hz)
    (by rw [add_sub_cancel_left]; exact hS a ha) (Y z.1) (Z z.2)

#print axioms packet_heredity
#print axioms integer_heredity
#print axioms tube_mass
end Cyclic.Orders.Relative
end
