import OrdersGateLattice

/-! Choose a simultaneously reduced basis of the kernel.
Its distortion is charged using the rank bound alone. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

open NearFour.Exact.FlagBasis NearFour.Reduction

def loss (k : ℕ) := (k+3)*(2+4*k)

theorem frame (B : Fin d → G) (hd : d ≤ 2^k) (ha : loss k ≤ a) :
    ∃ r : ℕ, Nonempty (Frame B r a) := by
  let r := finrank ℝ (hull (lattice B))
  have hr : r ≤ d := (Submodule.finrank_le (hull (lattice B))).trans_eq (by
    rw [finrank_pi,Fintype.card_fin])
  obtain ⟨β,c,hβ,hc,he,_,hv,hδ⟩ := from_space (Λ:=lattice B)
    (finite_lattice B) (show finrank ℝ (hull (lattice B)) = r from rfl) (hr.trans hd)
  choose v hz hb using fun i => mem_lattice.mp (hβ i)
  have hz' (z : Z d) (h : read B z = 0) : realZ z ∈ lattice B :=
    mem_lattice.mpr ⟨z,h,rfl⟩
  refine ⟨r,⟨v,c,hr,hz,fun z h => hc _ (hz' z h),?_,?_,?_⟩⟩
  · intro z h
    simp only [hb]
    exact he _ (Submodule.subset_span (hz' z h))
  · intro i x
    rw [hb]
    exact (hv i x).trans (mul_le_mul_of_nonneg_right ((distortion_dyadic (hr.trans hd)).trans
      (pow_le_pow_right₀ (by norm_num) ha)) (norm_nonneg x))
  intro i j
  rw [hb,hδ]

#print axioms frame
end Cyclic.Orders.Joint.Gate
end
