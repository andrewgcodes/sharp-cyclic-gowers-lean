import OrdersRadixHighOrbit

/-! Cancellation of the common factor in the exponents
keeps all three return conditions, including when the high
modulus is a power of the low modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
variable {D : Low p → Prop} {β : Low p → ZMod P}
variable {Q : ZMod (P*p^2) → ℂ}
variable {η : ℝ}
open Rebase (ClockTriple word visit)
open Nil (Vec Model)
variable {d n K : ℕ} {G : Model d} {a b c : Vec d}


lemma cancel_radix [NeZero p] (i : ℕ) : P*p^2 ∣ p^2*i ↔ P ∣ i := by
  rw [Nat.mul_comm P]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos p) 2) ?_⟩
    rw [← Nat.mul_assoc,hk]
  exact fun h => Nat.mul_dvd_mul_left _ h

theorem high_period [NeZero p] (h : ClockTriple (P*p^2) p G a b c) :
    ClockTriple P p G (G.pow a (p^2)) b c := by
  refine ⟨commute_power h.first _,commute_power h.second _,h.low,?_⟩
  intro i j k
  have he := h.period (p^2*i) j k
  rw [word,G.pow_mul,cancel_radix] at he
  exact he

theorem read_sample [NeZero P] [NeZero p] {F : Vec d → ℂ}
    (hv : ∀ (x : ZMod (P*p^2)) (z : Low p), F (visit G a b c x z) =
      (Rebase.gate z : ℂ) * Q (x+(shift z : ZMod (P*p^2)))) {z : Low p} (hz : Narrow z) (v : ZMod P) :
    F (visit G (G.pow a (p^2)) b c v z) = sample Q z v := by
  rw [← high_visit,hv,hz.gate,Complex.ofReal_one,one_mul,sample,packing_apply]

#print axioms cancel_radix
#print axioms high_period
#print axioms read_sample

end Cyclic.Orders.Joint.Radix
end
