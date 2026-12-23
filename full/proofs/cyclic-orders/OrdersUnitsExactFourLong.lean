import OrdersUnitsExactFourGrid

/-! A short-grid count for the long basis vectors. Inside the grid,
an integral difference in the kernel has zero long coordinates by
duality. The image and the short span then account for every point. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.KernelGrid
open Module Finset
open Coord (integral)
open scoped Classical
set_option autoImplicit false

structure System {r h : ℕ} (B : Vec r →ₗ[ℝ] Vec h) (d : ℕ) (K : ℝ) where
  dim : d = finrank ℝ B.ker
  primal : Fin d → Vec r
  dual : Vec r →ₗ[ℝ] Vec d
  grid : ∀ i, primal i ∈ lattice B
  whole : ∀ x ∈ lattice B, ∀ i, ∃ m : ℤ, dual x i = (m:ℝ)
  decomp : ∀ x, B x = 0 → x = ∑ i, dual x i • primal i
  control : ∀ i x, |dual x i| * ‖primal i‖ ≤ K * ‖x‖
  basis : ∀ i j, dual (primal j) i = if i = j then 1 else 0

namespace System
variable {r d h : ℕ} {B : Vec r →ₗ[ℝ] Vec h} {K : ℝ} (T : System B d K)

def long (n : ℕ) := univ.filter (fun i => K * (2:ℝ)^n < ‖T.primal i‖)
lemma mem_long (n : ℕ) (i : Fin d) :
    i ∈ T.long n ↔ K * (2:ℝ)^n < ‖T.primal i‖ := by simp [long]

def shortSpan (n : ℕ) : Submodule ℝ (Vec r) :=
  Submodule.span ℝ (Set.range (fun i : ↥(T.long n)ᶜ => T.primal i.val))

lemma short_dim (n : ℕ) : finrank ℝ (T.shortSpan n) + (T.long n).card ≤ d := by
  have hv : finrank ℝ (T.shortSpan n) ≤ Fintype.card ↥(T.long n)ᶜ :=
    finrank_range_le_card (R := ℝ) (fun i : ↥(T.long n)ᶜ => T.primal i.val)
  rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at hv
  have h := card_le_univ (T.long n)
  rw [Fintype.card_fin] at h
  omega

lemma long_vanish (hk : 0 ≤ K) (n : ℕ) (x : Vec r) (hx : x ∈ lattice B)
    (hx' : ‖x‖ ≤ (2:ℝ)^n) (i : Fin d) (hi : i ∈ T.long n) : T.dual x i = 0 := by
  have hb := ((T.control i x).trans (mul_le_mul_of_nonneg_left hx' hk)).trans_lt
    ((T.mem_long n i).mp hi)
  have hs : |T.dual x i| < 1 := by
    by_contra! h
    exact hb.not_ge (le_mul_of_one_le_left (norm_nonneg _) h)
  obtain ⟨m,hm⟩ := T.whole x hx i
  rw [hm,← Int.cast_abs] at hs
  have hh : |m| < 1 := by exact_mod_cast hs
  rw [abs_lt] at hh
  rw [hm,show m=0 by omega,Int.cast_zero]

lemma short_mem (hk : 0 ≤ K) (n : ℕ) (x : Vec r) (hx : x ∈ lattice B)
    (hx' : ‖x‖ ≤ (2:ℝ)^n) : x ∈ T.shortSpan n := by
  rw [T.decomp x hx.2]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ T.long n
  · rw [T.long_vanish hk n x hx hx' i hi,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self (f := fun j : ↥(T.long n)ᶜ => T.primal j.val) ⟨i,mem_compl.mpr hi⟩))

theorem long_count (hk : 0 ≤ K) (n a : ℕ)
    (hint : ∀ x, integral x → integral (B x)) (hb : ∀ x, ‖B x‖ ≤ (2:ℝ)^a * ‖x‖) :
    n * (T.long n).card ≤ (a+2)*r := by
  have hp := packing B hint (T.shortSpan n) n a hb (T.short_mem hk n)
  have hr : finrank ℝ B.range + d = r := by
    rw [T.dim,B.finrank_range_add_finrank_ker,finrank_fin_fun]
  have hc := T.short_dim n
  apply Nat.le_of_add_le_add_left (a := n*r)
  calc
    _ ≤ ((n+a+2)*finrank ℝ B.range + n*finrank ℝ (T.shortSpan n)) + n*(T.long n).card :=
      Nat.add_le_add_right hp _
    _ = n*(finrank ℝ B.range + (finrank ℝ (T.shortSpan n)+(T.long n).card)) +
        (a+2)*finrank ℝ B.range := by ring
    _ ≤ n*r + (a+2)*r := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))

#print axioms long_count
end System
end Cyclic.Orders.NearFour.Exact.KernelGrid
end
