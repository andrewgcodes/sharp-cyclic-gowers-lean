import OrdersArityWitness
import OrdersArityReport

/-! One orbit for the cutoff and the masked scalar gives
the asymmetric variation bound on that same orbit. No
division by a small or vanishing cutoff is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Endpoint
open Finset Gowers
open NearFour (blockIndex)
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p k d n D A B C : ℕ}


open Nil.Transfer

def Masked {p : ℕ} [NeZero p] (k D n : ℕ) (g : ZMod p → ℂ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (t : ZMod N) (q : Fin (copies N p)),
    ∃ r ≤ D, ∃ G : Nil.Model r, G.step = k ∧ G.Realized ∧
      ∃ u, G.Linear N u ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (G.pow u i)) ∧
      ∀ x y : ZMod N,
        |cutoff (x-t) - cutoff (y-t)| ≤ (2:ℝ)^n * G.dist (G.orbit u x) (G.orbit u y) ∧
        ‖pullTest t q.val g x - pullTest t q.val g y‖ ≤
          (2:ℝ)^n * G.dist (G.orbit u x) (G.orbit u y)

lemma remove_mask {u v : ℂ} {a b L : ℝ} (hv : ‖v‖ ≤ 1) (ha : |a-b| ≤ L)
    (hu : ‖(a:ℂ)*u - (b:ℂ)*v‖ ≤ L) : |a| * ‖u-v‖ ≤ L+L := by
  have he : (a:ℂ)*(u-v) = ((a:ℂ)*u - (b:ℂ)*v) - ((a-b:ℝ):ℂ)*v := by
    rw [Complex.ofReal_sub]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,he]
  refine (norm_sub_le _ _).trans (add_le_add hu ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans ha

theorem Masked.block [NeZero p] {g : ZMod p → ℂ} (h : Masked k D n g) (hg : Bdd g) :
    Block k D (n+1) g := by
  intro N _ t q
  obtain ⟨r,hr,G,hs,hG,u,hu,hi,he⟩ := h t q
  refine ⟨r,hr,G,hs,hG,u,hu,hi,fun x y => ?_⟩
  obtain ⟨ha,hb⟩ := he x y
  rw [pow_succ,mul_two,add_mul]
  exact ⟨ha.trans (le_add_of_nonneg_right ((abs_nonneg _).trans ha)),
    remove_mask (hg (blockIndex p t q.val y)) ha hb⟩

#print axioms remove_mask
#print axioms Masked.block

end Cyclic.Orders.Joint.Endpoint
end
