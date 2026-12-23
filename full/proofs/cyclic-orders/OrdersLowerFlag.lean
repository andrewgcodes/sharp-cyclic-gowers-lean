import OrdersLowerFlagFreeze
import OrdersLowerFlagAugment

/-! All orders, at the two scales t² and t^(r+1).
The dependence on the arity is confined to the fixed coefficients. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Gowers NearFour NearFour.Exact
open Sharp (eps)
set_option autoImplicit false

namespace Local

def base (A r : ℕ) := A*(r+1)+r+4
def cost (r : ℕ) := 10000 + (600*2^r)*4 + (600*2^r)*roles r

lemma base_bound {A r t : ℕ} (ht : 2 ≤ t) :
    A*t^2 * (r+1) + r + 4 ≤ base A r * t^2 := by
  rw [base,add_mul,add_mul,mul_right_comm A]
  have h : 1 ≤ t^2 := by exact Nat.one_le_pow 2 _ (by omega)
  have hr := Nat.le_mul_of_pos_right r h
  omega

lemma list_bound {A r t m d : ℕ} (ht : 2 ≤ t)
    (hm : m ≤ A*t^2) (hd : d ≤ A*t^(r+1)) :
    m+d ≤ 2^(base A r*t^2) := by
  have ht' : t ≤ t^2 := Nat.le_self_pow (by decide) t
  have hb : A*t^2 ≤ 2^(A*t^2) := Nat.lt_two_pow_self.le
  have hu : m ≤ 2^(A*t^2*(r+1)) :=
    (hm.trans hb).trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))
  have hv : d ≤ 2^(A*t^2*(r+1)) := by
    rw [pow_mul]
    apply hd.trans
    apply le_trans _ (Nat.pow_le_pow_left hb (r+1))
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) A) (Nat.pow_le_pow_left ht' _)
  apply (Nat.add_le_add hu hv).trans
  rw [← mul_two,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  have h := base_bound (A := A) (r := r) ht
  omega

lemma budgets {n r N : ℕ} (h : n+r+3 ≤ N) (a : ℕ) :
    n+1+1+qBits n r N*roles r ≤ cost r*N ∧
    outer N + qBits n r N ≤ cost r*N ∧
    outer N + accuracy r (qBits n r N) a + qBits n r N ≤ a + cost r*N := by
  have hq : qBits n r N ≤ (600*2^r)*N := by
    rw [qBits,mul_right_comm 600]
    exact Nat.mul_le_mul_right _ (by unfold bBits jBits;omega)
  have hu : qBits n r N * roles r ≤ (600*2^r)*roles r*N := by
    rw [mul_right_comm (600*2^r)]
    exact Nat.mul_le_mul_right _ hq
  have hw : outer N ≤ 8000*N := by unfold outer kBits bBits jBits;omega
  unfold accuracy cost
  rw [add_mul,add_mul,mul_right_comm (600*2^r) 4 N]
  omega

end Local
open Local

theorem hall (r : ℕ) (hr : 2 ≤ r) : Hall r := by
  intro A hA
  let C := cost r * base A r
  have hC : 1 ≤ C := by change 0 < C; unfold C cost base; positivity
  refine ⟨C,hC,fun D _ => ⟨D+C,by omega,?_⟩⟩
  intro t ht p m d _ f γ χ Z T s E ξ hf hd hh hs
  have hn : 2 ≤ A*t^2 :=
    ht.trans ((Nat.le_self_pow (by decide) t).trans (Nat.le_mul_of_pos_left _ hA))
  have hc : A*t^2+r+3 ≤ base A r*t^2 := by
    have h := base_bound (A := A) (r := r) ht
    have h' := Nat.le_mul_of_pos_right (A*t^2) (show 0 < r+1 by omega)
    omega
  have hl := list_bound ht hh.lifts.size hd
  obtain ⟨q,hq,hb,E',hE,hden,hu⟩ := freeze hf hh hs hn hc hl (D*t^(r+1))
  obtain ⟨h₁,h₂,h₃⟩ := budgets hc (D*t^(r+1))
  rw [← Nat.mul_assoc (cost r)] at h₁ h₂ h₃
  have ha := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0 < t)
    (show 2 ≤ r+1 by omega))
  refine ⟨q,hq,hb.trans (Nat.pow_le_pow_right (by decide) (le_trans (Nat.le_add_left _ _) h₁)),
    E',hE,(eps_le h₁).trans hden,?_⟩
  intro h he
  apply (hu h he).mono _ h₂
  rw [add_mul]
  exact h₃.trans (Nat.add_le_add_left ha _)

#print axioms augment
#print axioms hall
end Cyclic.Orders.Flag
end
