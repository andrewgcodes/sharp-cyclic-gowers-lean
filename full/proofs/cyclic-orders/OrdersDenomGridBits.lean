import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! A product version of the random-bit argument for simultaneous denominators.
The product over all bit arrays packages the contribution from every prime
power at once. Toggling one bit in each row recovers any specified diagonal. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.DenomGrid
open Finset Function
open scoped Classical BigOperators
set_option autoImplicit false
variable {ι X : Type}

theorem lcm_pow_dvd {s : Finset X} {f : X → ℕ} {a n : ℕ} (ha : a ≠ 0)
    (hf : ∀ x ∈ s, f x ≠ 0) (h : ∀ x ∈ s, f x ^ n ∣ a) :
    s.lcm f ^ n ∣ a := by
  by_cases hs : s.Nonempty
  · apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (lcm_ne_zero_iff.mpr hf)) ha).mp
    intro p
    obtain ⟨x,hx,hp⟩ := s.exists_mem_eq_sup hs (fun x => (f x).factorization p)
    have hh := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (hf x hx)) ha).mpr (h x hx) p
    rw [Nat.factorization_pow, Finsupp.smul_apply, factorization_lcm hf p, hp]
    rw [Nat.factorization_pow, Finsupp.smul_apply] at hh
    exact hh
  · simp [not_nonempty_iff_eq_empty.mp hs]

def toggle (i : ι) (x : X) (b : ι → Finset X) : ι → Finset X :=
  update b i (if x ∈ b i then (b i).erase x else insert x (b i))

theorem toggle_involutive (i : ι) (x : X) : Involutive (toggle i x) := by
  intro b
  by_cases hx : x ∈ b i
  · simp [toggle,hx,insert_erase hx]
  · simp [toggle,hx]

def force (s : Finset ι) (x : X) (b : ι → Finset X) : ι → Finset X :=
  fun j => if j ∈ s then {x} else b j

theorem force_insert (s : Finset ι) (i : ι) (x : X) (b : ι → Finset X) :
    force (insert i s) x b = update (force s x b) i {x} := by
  funext j
  by_cases hj : j = i
  · subst j; simp [force]
  · simp [force,hj]

theorem force_toggle (s : Finset ι) (i : ι) (hi : i ∉ s) (x : X) (b : ι → Finset X) :
    force s x (toggle i x b) = toggle i x (force s x b) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [force,toggle,hi]
  · simp [force,toggle,hj]

variable [Fintype ι] [Fintype X]

theorem force_prod_dvd (d : (ι → Finset X) → ℕ)
    (hd : ∀ b i x, d (update b i {x}) ∣ d b * d (toggle i x b))
    (x : X) (s : Finset ι) :
    (∏ b, d (force s x b)) ∣ (∏ b, d b) ^ (2 ^ s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : ∀ b : ι → Finset X, force ∅ x b = b := by intro b; funext j; simp [force]
    simp [h]
  | @insert i s hi ih =>
    have dv : (∏ b, d (force (insert i s) x b)) ∣
        ∏ b, d (force s x b) * d (force s x (toggle i x b)) := by
      apply prod_dvd_prod_of_dvd
      intro b _
      rw [force_insert,force_toggle s i hi]
      exact hd _ i x
    have eq : (∏ b, d (force s x (toggle i x b))) = ∏ b, d (force s x b) :=
      Equiv.prod_comp ((toggle_involutive i x).toPerm _) (fun b => d (force s x b))
    rw [prod_mul_distrib,eq] at dv
    rw [card_insert_of_notMem hi,pow_succ,pow_mul,pow_two]
    exact dv.trans (Nat.mul_dvd_mul ih ih)

/-- The lcm of the singleton denominators is bounded independently of the
number of inputs. A bit in every row is chosen for every input. -/
theorem bits_lcm {Q : ℕ} (d : (ι → Finset X) → ℕ)
    (hpos : ∀ b, d b ≠ 0) (hbound : ∀ b, d b ≤ Q)
    (hd : ∀ b i x, d (update b i {x}) ∣ d b * d (toggle i x b)) :
    univ.lcm (fun x : X => d (fun _ => {x})) ≤ Q ^ (2 ^ Fintype.card ι) := by
  let n := Fintype.card (ι → Finset X)
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hprod : (∏ b, d b) ≠ 0 := prod_ne_zero_iff.mpr fun b _ => hpos b
  apply (Nat.pow_le_pow_iff_left hn).mp
  have h : univ.lcm (fun x : X => d (fun _ => {x})) ^ n ∣
      (∏ b, d b) ^ (2 ^ Fintype.card ι) := by
    apply lcm_pow_dvd (pow_ne_zero _ hprod) (fun _ _ => hpos _)
    intro x _
    have hh : ∀ b : ι → Finset X, force univ x b = fun _ => {x} := by
      intro b; funext j; simp [force]
    simpa [hh,n] using force_prod_dvd d hd x univ
  refine (Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hprod)) h).trans ?_
  rw [← pow_mul,Nat.mul_comm (2 ^ Fintype.card ι) n,pow_mul]
  exact Nat.pow_le_pow_left (by
    simpa [n] using (prod_le_prod (s := univ) (f := d) (g := fun _ => Q)
      (fun _ _ => Nat.zero_le _) (fun b _ => hbound b))) _

#print axioms bits_lcm
end Cyclic.Orders.NearFour.Exact.DenomGrid
end
