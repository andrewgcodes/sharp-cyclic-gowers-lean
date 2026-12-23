import OrdersRecloseArc

/-! One short list of scalars detects every
nonzero residue in a small image. No independence between
the original probes is required. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open scoped Matrix
open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
variable {d n p : ℕ} {I : Type} {a : I → Fin d → ℤ}
open Sharp (eps)
open Cube (pr)
variable {b : ℕ} [Fact (Nat.Prime p)]


theorem arc_detection (hb : 1 ≤ b) (hp : 2^(n+3) ≤ p) (S : Finset (ZMod p))
    (hs : S.card ≤ 2^(n*b)) :
    ∃ c : Fin b → ZMod p, ∀ a ∈ S, (∀ j, |center (c j*a)| ≤ eps (n+3)) → a = 0 := by
  let D := S.erase 0
  let bad := fun (a : D) (c : Fin b → ZMod p) => ∀ j, |center (c j*a.val)| ≤ eps (n+3)
  have h₀ (a : D) : pr (bad a) ≤ eps ((n+1)*b) :=
    multi_arc hp (mem_erase.mp a.property).1 b
  have h₁ := Cube.pr_union_bound h₀
  have hm : Counting.size ↥D * eps ((n+1)*b) < 1 := by
    have hc : D.card ≤ 2^(n*b) := card_erase_le.trans hs
    have hlt : (D.card:ℝ) < 2^((n+1)*b) := by
      exact_mod_cast (lt_of_le_of_lt hc (Nat.pow_lt_pow_right (by decide)
        (show n*b < (n+1)*b by rw [add_mul,one_mul];omega)))
    rw [Counting.size,Fintype.card_coe,eps,mul_one_div,div_lt_iff₀ (by positivity),one_mul]
    exact hlt
  obtain ⟨c,hc⟩ := Cube.pr_exists (show 0 < pr (fun c => ¬ ∃ a, bad a c) by
    rw [Cube.pr_not]
    exact sub_pos.mpr (h₁.trans_lt hm))
  refine ⟨c,?_⟩
  intro a ha h
  by_contra hne
  exact hc ⟨⟨a,mem_erase.mpr ⟨hne,ha⟩⟩,h⟩

#print axioms arc_detection

end Cyclic.Orders.Joint.Reclose
end
