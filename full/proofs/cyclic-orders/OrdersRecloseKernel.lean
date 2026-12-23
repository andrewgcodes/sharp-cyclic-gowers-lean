import OrdersRecloseSaturation

/-! Choose the real space after finishing the dual
restrictions. It is spanned by all bounded rows annihilated
on the remaining set. No choice of a bounded inverse to the
basis matrix is required. -/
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


variable {X : Type} (U : Set X) (f : X → Fin d → ZMod p)

def weakRows (M : ℕ) := {z : Fin d → ℤ //
    (∀ j, (z j).natAbs ≤ M) ∧ ∀ x ∈ U, ev (f x) z = 0}

def weakSpace (M : ℕ) : Submodule ℝ (Vec d) :=
  rowSpace (fun z : weakRows U f M => z.val)

lemma weak_mem {M : ℕ} (z : Fin d → ℤ)
    (hz : ∀ j, (z j).natAbs ≤ M) (hf : ∀ x ∈ U, ev (f x) z = 0) :
    cast d z ∈ weakSpace U f M :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨z,hz,hf⟩,rfl⟩)

lemma weak_zero [Fact (Nat.Prime p)] {M : ℕ} (hn : 2 ≤ n) (hd : d ≤ n)
    (hl : 2^(n^5) < p) (hm : M ≤ 2^n)
    (x : X) (hx : x ∈ U) (z : Fin d → ℤ)
    (hz : cast d z ∈ weakSpace U f M) : ev (f x) z = 0 :=
  row_saturation (a:=fun z : weakRows U f M => z.val) hn hd hl
    (fun i j => (i.property.1 j).trans hm) (f x) (fun i => i.property.2 x hx) z hz

#print axioms weak_mem
#print axioms weak_zero

end Cyclic.Orders.Joint.Reclose
end
