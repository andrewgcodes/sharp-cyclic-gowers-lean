import OrdersEndpointMasked

/-! Charge an exceptional set once under the original
product measure. Only the average error of the final disk
matters after all the signed comparisons. -/
noncomputable section
namespace Cyclic.Orders.Joint.Endpoint
open Finset Gowers
open NearFour (blockIndex)
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p k d n D A B C : ℕ}


variable {T : Type} [Fintype T] [Nonempty T] {g h : T → ℂ} {ε : ℝ}

def missed (E : T → Prop) := 𝔼 x, if E x then (0:ℝ) else 1

theorem mean_loss (E : T → Prop) (hg : Bdd g) (hh : Bdd h) (hε : 0 ≤ ε)
    (he : ∀ x, E x → ‖g x-h x‖ ≤ ε) :
    (𝔼 x, ‖g x-h x‖) ≤ ε + 2*missed E := by
  have ht (x : T) : ‖g x-h x‖ ≤ ε + 2 * (if E x then (0:ℝ) else 1) := by
    by_cases hx : E x
    · simpa only [if_pos hx,mul_zero,add_zero] using he x hx
    rw [if_neg hx,mul_one]
    exact (norm_sub_le _ _).trans (by linarith [hg x,hh x])
  refine (expect_le_expect (s:=univ) (fun x _ => ht x)).trans_eq ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,missed]

theorem gain [Fact (Nat.Prime p)] {f : ZMod p → ℝ} (hf : Glue.unit f)
    {G H : X p k → ℂ}
    (hs : eps n ≤ (𝔼 x, avg (fun z => (f z:ℂ)) x * conj (G x)).re)
    (he : (𝔼 x, ‖G x-H x‖) ≤ eps (n+1)) :
    eps (n+1) ≤ ‖𝔼 x, avg (fun z => (f z:ℂ)) x * conj (H x)‖ := by
  have hb : Bdd (fun z => (f z:ℂ)) := fun z => by simpa using hf z
  have ht : (𝔼 x, ‖conj (G x)-conj (H x)‖) ≤ eps (n+1) := by
    simpa only [← map_sub,Complex.norm_conj] using he
  refine le_trans ?_ (Pin.taper hb (fun x => conj (G x)) (fun x => conj (H x))
    (hs.trans (Complex.re_le_norm _)) ht)
  rw [Pin.half]
  linarith

#print axioms mean_loss
#print axioms gain

end Cyclic.Orders.Joint.Endpoint
end
