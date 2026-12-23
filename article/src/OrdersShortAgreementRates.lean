import OrdersShortAgreementDefs

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate

def Rate (f : ℕ → ℕ) := ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ n^C

namespace Rate
variable {f g : ℕ → ℕ}

lemma self : Rate (fun n => n) := ⟨1,le_rfl,fun _ _ => by simp⟩

lemma const (a : ℕ) : Rate (fun _ => a) := by
  refine ⟨a+1,by omega,fun n hn => le_trans ?_ (Nat.pow_le_pow_left hn _)⟩
  exact (Nat.le_succ _).trans Nat.lt_two_pow_self.le

lemma add (hf : Rate f) (hg : Rate g) : Rate (fun n => f n + g n) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b+1,by omega,fun n hn => ?_⟩
  rw [pow_succ]
  exact (Nat.add_le_add ((hf n hn).trans (Nat.pow_le_pow_right (by omega) (by omega : a ≤ a+b)))
    ((hg n hn).trans (Nat.pow_le_pow_right (by omega) (by omega : b ≤ a+b)))).trans
      (by rw [← mul_two];exact Nat.mul_le_mul_left _ hn)

lemma mul (hf : Rate f) (hg : Rate g) : Rate (fun n => f n * g n) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a+b,by omega,fun n hn => by rw [pow_add];exact Nat.mul_le_mul (hf n hn) (hg n hn)⟩

lemma pow (hf : Rate f) (k : ℕ) : Rate (fun n => f n^k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma comp (hf : Rate f) (hg : Rate g) (h : ∀ n : ℕ, 2 ≤ n → 2 ≤ g n) :
    Rate (fun n => f (g n)) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨b*a,by exact Nat.mul_pos hb ha,fun n hn => (hf _ (h n hn)).trans
    (by rw [pow_mul];exact Nat.pow_le_pow_left (hg n hn) _)⟩

end Rate

lemma le_two (a : ℕ) : a ≤ 2^a := Nat.lt_two_pow_self.le

lemma le_pow {a c : ℕ} (hc : 1 ≤ c) : a ≤ a^c := Nat.le_self_pow (by omega) a

end Propagate

end Cyclic.Orders.Agreement
end
