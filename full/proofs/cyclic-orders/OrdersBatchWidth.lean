import OrdersBatchAssemble

/-! Record the dependence of the intersection rank on
the old rank and the number of coordinates separately. The new
term is quadratic in the bit scale per coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Batch
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}


theorem bound (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n d s : ℕ}, N ≤ n → 2 ≤ n → s ≤ A*n^3 → d ≤ A*n^4 →
      NearFour.Three.Family 9 (A*n) n s d (C*(1+d+s*n)) := by
  obtain ⟨C,N,hC,h⟩ := Wide.intersection 1 le_rfl A ha
  refine ⟨C,N,hC,?_⟩
  intro n d s hN hn hs hd X _ _ P W
  obtain ⟨j,U,hj,hU⟩ := h hN hn le_rfl (by simp) hs hd P W
  refine ⟨j,U,hj,(by norm_num : (9:ℝ)/10 ≤ 99/100).trans (hU.trans (pr_mono ?_))⟩
  intro a ha v hv
  apply ha v
  intro i
  obtain ⟨x,y,hx,hy,he⟩ := hv i
  exact ⟨x,y,hx,hy,he.symm⟩

variable {K L D : ℕ}

def width (K L A : ℕ) := K+L+(1+2*K+A)+3

lemma rates (ha₀ : 1 ≤ A) (hn : 1 ≤ n) (hv : v ≤ A*n) (hd : d ≤ A*n^3) (he : e ≤ n) :
    K*n*v ≤ (width K L A+K*A)*n^3 ∧
    d ≤ (width K L A+K*A)*n^4 ∧
    K*n+(L*n+1+(budget n (K*n)+e)+1)+1 ≤ (width K L A+K*A)*n := by
  have ha : A ≤ width K L A := by unfold width;omega
  refine ⟨?_,hd.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hn (by decide))),?_⟩
  · apply (Nat.mul_le_mul_left _ hv).trans
    rw [show K*n*(A*n) = K*A*n^2 by ring]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right hn (by decide))
  have hu : K*n+(L*n+1+(budget n (K*n)+e)+1)+1 ≤ (K+L+(1+2*K+1)+3)*n := by
    unfold budget
    simp only [add_mul,mul_assoc,one_mul]
    omega
  apply hu.trans
  apply Nat.mul_le_mul_right
  unfold width
  omega

#print axioms bound
#print axioms rates
end Cyclic.Orders.Joint.Batch
end
