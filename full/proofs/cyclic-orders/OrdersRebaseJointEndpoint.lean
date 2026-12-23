import OrdersRebaseJointWitness

/-! A single normalized fourth-order witness has a joint
realization at every low modulus. The two width bounds and
the correlation exponent are uniform in both moduli. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
open scoped ComplexConjugate
open Gowers
open Sharp (eps)
open ArrayLift (Layer profile)
variable {N p n C A K : ℕ}


def budget (A C : ℕ) := max 1 (max (widthBudget C) (readBits C+1+max (A+2) C))

lemma budget_exponent (A C : ℕ) (hn : 1 ≤ n) :
    readBits C*n+1+max (A+2) C*n ≤ budget A C*n := by
  have hh : readBits C+1+max (A+2) C ≤ budget A C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine le_trans ?_ (Nat.mul_le_mul_right n hh)
  rw [add_mul,add_mul,one_mul]
  omega

theorem joint_endpoint (A : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) [NeZero N],
      ∀ f : ZMod N → ℂ, Bdd f → eps (A*n) ≤ U 4 f →
      ∃ Q : ZMod N → ℂ, Bdd Q ∧ eps (K*n) ≤ ‖𝔼 x, f x * conj (Q x)‖ ∧
        ∀ (p : ℕ) [NeZero p], JointWitness K n p Q := by
  obtain ⟨C,_,H⟩ := joint_normal A
  refine ⟨budget A C,le_max_left _ _,?_⟩
  intro n hn N _ f hf hu
  obtain ⟨g,_,hc,hg⟩ := H n hn N f hf hu
  have hn' : 1 ≤ n := by omega
  have hw : widthBudget C ≤ budget A C := (le_max_left _ _).trans (le_max_right _ _)
  have hh (p : ℕ) [NeZero p] : JointWitness (budget A C) n p (result C n g) :=
    (hg p).witness hn' hw
  refine ⟨result C n g,(hh 1).disk,?_,hh⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := (hg 1).observe hn'
  have hb := scale_pairing (readBits C*n) he hc
  simp only [scaleRead,he] at hb
  exact (Sharp.Select.eps_mono (budget_exponent A C hn')).trans hb

#print axioms budget_exponent
#print axioms joint_endpoint

end Cyclic.Orders.Joint.Rebase
end
