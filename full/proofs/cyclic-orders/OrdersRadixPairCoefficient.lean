import OrdersRadixPairTest
import OrdersCrossingHits
import OrdersCrossingWindow

/-! Unpack the original correlation into one Fourier
coefficient at each low pair. At any high shift the same
coefficient is multiplied by the corresponding character. -/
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
variable [NeZero p] [NeZero P] {D : Low p → Prop} {β : Low p → ZMod P}
variable {Q : ZMod (P*p^2) → ℂ}


def sample (Q : ZMod (P*p^2) → ℂ) (z : Low p) (v : ZMod P) :=
  Q (packing p P (z,v))

def response (Q : ZMod (P*p^2) → ℂ) (β : Low p → ZMod P) (z : Low p) :=
  hat (sample Q z) (β z)

lemma response_bound (hQ : Bdd Q) (β : Low p → ZMod P) (z : Low p) :
    ‖response Q β z‖ ≤ 1 :=
  Crossing.hat_bdd (u:=sample Q z) (fun v => hQ (packing p P (z,v))) _

theorem response_shift (Q : ZMod (P*p^2) → ℂ) (β : Low p → ZMod P)
    (z : Low p) (u : ZMod P) :
    (𝔼 v, sample Q z (v+u) * conj (chi (β z) v)) = response Q β z * chi (β z) u :=
  Crossing.translate_hat (sample Q z) (β z) u

theorem test_pairing (D : Low p → Prop) (β : Low p → ZMod P) (Q : ZMod (P*p^2) → ℂ) :
    (𝔼 x, test D β x * conj (Q x)) =
    𝔼 z, if D z then conj (response Q β z) else 0 := by
  let f := fun x => test D β x * conj (Q x)
  change (𝔼 x, f x) = _
  rw [← Fintype.expect_equiv (packing p P) (fun t => f (packing p P t)) f
    (fun _ => rfl),Gowers.expect_prod]
  refine expect_congr rfl fun z _ => ?_
  by_cases hz : D z
  · rw [if_pos hz,response,hat,conj_expect]
    refine expect_congr rfl fun v _ => ?_
    simp only [f,test_apply,hz,if_true,sample,map_mul,Complex.conj_conj]
    exact mul_comm _ _
  simp [f,test_apply,hz]

#print axioms response_bound
#print axioms response_shift
#print axioms test_pairing

end Cyclic.Orders.Joint.Radix
end
