import OrdersBracketExactFourResidual

/-! One common modulus is used for every simultaneous row. Restore
the moderate affine terms after reducing the possibly unbounded form.
All estimates here use the selected lifts on the actual retained set. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

namespace Rechart
open ShortGrid
variable {r' s' : ℕ} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'} {S : ZMod p × ZMod p → Prop}

lemma ambient {k : ℕ} (h : k ≤ m+9*n) : (k:ℝ) ≤ budget m n := by
  unfold budget
  exact_mod_cast h.trans Nat.lt_two_pow_self.le

lemma multiplier (X : Chart m n (rows S) Z Z') (Yc : Chart m n (cols S) Y Y') :
    X.q * Yc.q ≤ 2^(6*n) := by
  exact (Nat.mul_le_mul X.upper Yc.upper).trans_eq (by
    rw [← pow_add,show 3*n+3*n = 6*n by omega])

theorem test_row (hn : 1 ≤ n)
    (X : Chart m n (rows S) Z Z') (Yc : Chart m n (cols S) Y Y')
    (hZ : Extends Z Z') (hY : Extends Y Y')
    (hr : r' ≤ n) (hs : s' ≤ n) (hd : d ≤ m)
    {f : ZMod p → ZMod p → Vec d} (hf : ∀ a x, S (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^m)
    (v : Fin d → ℤ) (hv : ∀ i, (v i).natAbs ≤ 2^(m+1))
    {F L : BiAffine r s} (hF : LocalIntegral m S Z Y F)
    (hL : ∀ a x, S (a,x) → |L.eval (Z a) (Y x)| ≤ (2:ℝ)^m ∧
        ∃ z : ℤ, (∑ i, (v i:ℝ)*f a x i) - F.eval (Z a) (Y x) - L.eval (Z a) (Y x) = z) :
    ∃ P : BiAffine r' s', ∀ a x, S (a,x) →
      ∃ z : ℤ, z.natAbs ≤ 2^((m+9*n)*7) ∧
        ((X.q * Yc.q:ℕ):ℝ)*(∑ i, (v i:ℝ)*f a x i) = P.eval (Z' a) (Y' x) + z := by
  obtain ⟨P,hP,hi⟩ := residual X Yc hF
  obtain ⟨π,hπ⟩ := hZ
  obtain ⟨ρ,hρ⟩ := hY
  let q := X.q*Yc.q
  refine ⟨addScaled P (Axis.pull L π ρ) q,fun a x h => ?_⟩
  have hw : Integral ((∑ i, (v i:ℝ)*f a x i) - F.eval (Z a) (Y x) -
      L.eval (Z a) (Y x)) := (hL a x h).2
  obtain ⟨z,hz⟩ := (hw.nsmul q).add (hi a x h)
  have he : (q:ℝ)*(∑ i, (v i:ℝ)*f a x i) =
      P.eval (Z' a) (Y' x) + q * L.eval (Z a) (Y x) + z := by
    unfold q at *
    linarith only [hz]
  refine ⟨z,?_,?_⟩
  · have hb : (2:ℝ) ≤ budget m n := le_self_pow₀ (by norm_num) (by omega)
    have hq : (q:ℝ) ≤ budget m n := by
      unfold budget
      exact_mod_cast (multiplier X Yc).trans (Nat.pow_le_pow_right (by decide)
        (by omega : 6*n ≤ m+9*n))
    have hx (i : Fin d) : |(v i:ℝ)| ≤ budget m n := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      unfold budget
      exact_mod_cast (hv i).trans (Nat.pow_le_pow_right (by decide)
        (by omega : m+1 ≤ m+9*n))
    have hm : (2:ℝ)^m ≤ budget m n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have ht := final_error hb hq (d := d) (r := r') (s := s') (ambient (by omega))
      (ambient (by omega)) (ambient (by omega)) (x := fun i => (v i:ℝ)) (y := f a x)
      hx (fun i => (hf a x h i).trans hm) ((hL a x h).1.trans hm) (hP a x) he
    unfold budget at ht
    rw [← pow_mul] at ht
    exact_mod_cast ht
  rw [eval_addScaled,Axis.eval_pull,hπ,hρ]
  exact he

#print axioms test_row
end Rechart
end Cyclic.Orders.NearFour.Exact
end
