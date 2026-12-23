import DenomExactFinish

/-! Consolidate the polynomial rank and bit bounds into a uniform
exponent. Its choice is made before the group or parameters are given. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


def Growth (f : ℕ → ℕ) := ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n → f n ≤ n^c

namespace Growth
variable {f g : ℕ → ℕ}

theorem base : Growth (fun n => n) :=
  ⟨1,fun _ _ => by simp⟩

theorem const (k : ℕ) : Growth (fun _ => k) :=
  ⟨k,fun _ hn => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn k)⟩

theorem add (hf : Growth f) (hg : Growth g) : Growth (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  have hu := (ha n hn).trans (Nat.pow_le_pow_right hp (Nat.le_add_right a b))
  have hv := (hb n hn).trans (Nat.pow_le_pow_right hp (Nat.le_add_left b a))
  exact (Nat.add_le_add hu hv).trans (by
    rw [← mul_two,pow_succ n (a+b)]
    exact Nat.mul_le_mul_left _ hn)

theorem mul (hf : Growth f) (hg : Growth g) : Growth (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun n hn => (Nat.mul_le_mul (ha _ hn) (hb _ hn)).trans_eq (pow_add n a b).symm⟩

theorem pow (hf : Growth f) (r : ℕ) : Growth (fun n => (f n)^r) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*r,fun n hn => (Nat.pow_le_pow_left (ha _ hn) r).trans_eq (pow_mul n a r).symm⟩
end Growth

theorem growth_budget (a b : ℕ) : Growth (budget a b) := by
  have h := Growth.base
  have one := Growth.const 1
  have hm : Growth (metricLength (pairLoss a b)) :=
    (h.mul (Growth.const (pairLoss a b))).pow 208000
  have hr : Growth (rationalRank a b) := (h.pow b).add (one.add hm)
  have hu : Growth (rationalBits a b) :=
    (((h.pow b).add one).mul ((Growth.const 64).mul hm)).add one
  have hi := h.mul (Growth.const (scale a))
  have hd : Growth (indRank a) := hi.pow 208000
  have hp : Growth (fun n => paletteRank (indRank a n)) :=
    ((((Growth.const 0).add hd).add hd).add hd).add hd
  exact (((Growth.const 2).add (hr.add (one.add hp))).add hu).add (hi.pow 1300000)

theorem uniform_budget (a b : ℕ) :
    ∃ C : ℕ, finalLoss a b ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      budget a b n ≤ n^C ∧ (budget a b n)^33 ≤ n^C := by
  obtain ⟨c,hc⟩ := growth_budget a b
  refine ⟨finalLoss a b+c+c*33,by omega,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  refine ⟨(hc n hn).trans (Nat.pow_le_pow_right hp (by omega)),?_⟩
  apply (Nat.pow_le_pow_left (hc n hn) 33).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hp (by omega)

#print axioms uniform_budget
end Cyclic.Denom.Exact
end
