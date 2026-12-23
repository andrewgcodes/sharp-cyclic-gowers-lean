import OrdersEndpointLoss

/-! A signed estimate on the original product is enough.
The approximating disk only needs one orbit per translated
block, common to the cutoff and the masked scalar. -/
noncomputable section
namespace Cyclic.Orders.Joint.Endpoint
open Finset Gowers
open NearFour (blockIndex)
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p k d n D A B C : ℕ}
open Arity
variable {b : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℝ}


def Public (d A B n : ℕ) {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℝ) : Prop :=
  ∃ G H : X p (d+2) → ℂ, Bdd G ∧ Bdd H ∧
    eps (A*n) ≤ (𝔼 x, avg (fun z => (f z:ℂ)) x * conj (G x)).re ∧
    (𝔼 x, ‖G x-H x‖) ≤ eps (A*n+1) ∧
    ∀ (a : X p (d+2)) (z : ZMod p), Masked (d+2) (B*n^(d+1)) (B*n)
      (fun x => H (fun i => a i + (commonSlope (d+2)*x+z)))

theorem public_of_guard {G H : X p (d+2) → ℂ} (hG : Bdd G) (hH : Bdd H)
    (hscore : eps (A*n) ≤ (𝔼 x, avg (fun z => (f z:ℂ)) x * conj (G x)).re)
    {E : X p (d+2) → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x, E x → ‖G x-H x‖ ≤ ε)
    (hbad : ε + 2*missed E ≤ eps (A*n+1))
    (hmask : ∀ (a : X p (d+2)) (z : ZMod p), Masked (d+2) (B*n^(d+1)) (B*n)
      (fun x => H (fun i => a i + (commonSlope (d+2)*x+z)))) :
    Public d A B n f :=
  ⟨G,H,hG,hH,hscore,(mean_loss E hG hH hε he).trans hbad,hmask⟩

theorem Public.readout (h : Public d A B n f) (hf : Glue.unit f) (hn : 1 ≤ n) :
    Readout d (A+B+1) n f := by
  obtain ⟨G,H,_,hH,hscore,he,hm⟩ := h
  refine ⟨fun x => conj (H x),⟨?_,?_⟩,(eps_le ?_).trans (gain hf hscore he)⟩
  · intro x
    rw [Complex.norm_conj]
    exact hH x
  · intro a z
    let g := fun x : ZMod p => H (fun i => a i + (commonSlope (d+2)*x+z))
    have hb : Bdd g := fun x => hH _
    have ht : Block (d+2) (B*n^(d+1)) (B*n+1) g :=
      Masked.block (k:=d+2) (D:=B*n^(d+1)) (n:=B*n) (g:=g) (hm a z) hb
    have hd : B*n^(d+1) ≤ (A+B+1)*n^(d+1) :=
      Nat.mul_le_mul_right _ (by omega : B ≤ A+B+1)
    have hbits : B*n+1 ≤ (A+B+1)*n := by rw [add_mul,add_mul,one_mul]; omega
    intro N _ t q
    obtain ⟨r,hr,M,hk,hM,u,hu,hi,hL⟩ := ht t q
    refine ⟨r,hr.trans hd,M,hk,hM,u,hu,hi,fun x y => ?_⟩
    have hl := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hbits)
      (M.dist_nonneg (M.orbit u x) (M.orbit u y))
    refine ⟨(hL x y).1.trans hl,?_⟩
    rw [← map_sub,Complex.norm_conj]
    exact (hL x y).2.trans hl
  rw [add_mul,add_mul,one_mul]
  omega

#print axioms public_of_guard
#print axioms Public.readout

end Cyclic.Orders.Joint.Endpoint
end
