import OrdersMomentsFlag
import OrdersControlExactFourEstimate
import OrdersOrderedFlagAdapter

/-! Apply the patch theorem to the ordinary graph with corrected steps.
The two bounded contributions to each step cost one additional bit. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open CenterGuard Gowers
variable {p m n r : ℕ} [NeZero p]
  {U : Fin m → ZMod p} {Z : ZMod p → Vec m}
  {y : X p r → Fin r → Vec m} {P : Form r m} {L : X p r → Vec m →ₗ[ℝ] ℝ}
  {E : X p r → Prop}

theorem Patch.mono {B C : ℝ} {j : ZMod p → ℝ} (h : Patch U B j) (hb : B ≤ C) :
    Patch U C j :=
  ⟨h.nn,h.le,h.localize,h.stable.mono hb⟩

theorem Ordinary.patch_integer (h : Ordinary n U Z y P L E) (q : X p r) (i : Fin r) :
    Nil.integral (y q i - tuple U (q i)) := by
  intro j
  obtain ⟨a,ha⟩ := h.integer q i j
  obtain ⟨b,hb⟩ := h.base_integer (q i) j
  exact ⟨a+b,by rw [Int.cast_add,← ha,← hb]; simp only [Pi.sub_apply]; abel⟩

theorem Ordinary.patch_bound (h : Ordinary n U Z y P L E) (q : X p r) (i : Fin r) :
    ‖y q i‖ ≤ (2:ℝ)^(n+1) := by
  have hz : ‖Z (q i)‖ ≤ (2:ℝ)^n :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => (Real.norm_eq_abs _).le.trans
      (h.lifts.bound _ j))
  rw [pow_succ,mul_two]
  exact (norm_le_norm_sub_add _ (Z (q i))).trans (add_le_add (h.bound q i) hz)

theorem ordinary_patches (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ, ∀ {p m : ℕ} [Fact (Nat.Prime p)],
    R ≤ p → ∀ {U : Fin m → ZMod p} {Z : ZMod p → Vec m}
      {y : X p r → Fin r → Vec m} {P : Form r m} {L : X p r → Vec m →ₗ[ℝ] ℝ}
      {E : X p r → Prop}, Ordinary n U Z y P L E →
      ∃ (j : Word r → ZMod p → ℝ) (F : X p r → Prop),
        (∀ w, Patch U ((2:ℝ)^(C*n)) (j w)) ∧ (∀ h, F h → E h) ∧ eps (C*n) ≤ Cube.pr F ∧
        ∀ h, F h →
          eps (C*n) ≤ Cube.pr (fun x => ∀ w, j w (vertex h x w) = 1) ∧
          ∃ D : Word r → Sharp.Z m, D ∅ = 0 ∧ (∀ w i, (D w i).natAbs ≤ 2^(C*n)) ∧
            ∀ x, (∀ w, j w (vertex h x w) ≠ 0) → ∀ w i,
              (D w i:ℝ) = tuple U x i + (∑ l ∈ w, y h l i) - tuple U (vertex h x w) i := by
  obtain ⟨c,hc,hs⟩ := patches r
  refine ⟨2*c,by omega,?_⟩
  intro n hn
  obtain ⟨R,hr⟩ := hs (n+1) (by omega)
  refine ⟨R,?_⟩
  intro p m _ hp U Z y P L E h
  obtain ⟨j,F,hj,hF,hf,hh⟩ := hr hp (h.lifts.size.trans (Nat.le_succ n)) U E y
    ((eps_le (Nat.le_succ n)).trans h.popular)
    (fun q _ => h.patch_integer q) (fun q _ => h.patch_bound q)
  have hc' : c*(n+1) ≤ 2*c*n := by nlinarith
  refine ⟨j,F,fun w => (hj w).mono (pow_le_pow_right₀ (by norm_num) hc'),hF,
    (eps_le hc').trans hf,?_⟩
  intro q hq
  obtain ⟨hm,D,hD,hd,he⟩ := hh q hq
  exact ⟨(eps_le hc').trans hm,D,hD,fun w i => (hd w i).trans
    (Nat.pow_le_pow_right (by decide) hc'),he⟩

#print axioms Patch.mono
#print axioms Ordinary.patch_integer
#print axioms Ordinary.patch_bound
#print axioms ordinary_patches
end Cyclic.Orders.Flag
end
