import DenomExactBox
import ShortBox

/-! §8.4, recovering a short list on a selected set of projected
vectors. The old list accounts for the error in the projection kernel.
The new list uses one generator per independent projected row, with the
two fixed denominators absorbed into the generators. -/

noncomputable section
namespace Cyclic.Short
open Matrix Finset Module Denom.Exact
set_option autoImplicit false

variable {V ι X : Type} [AddCommGroup V] [Module ℚ V] {n d k M : ℕ}

namespace Rank

theorem projected_bound (hn : 2 ≤ n) (hd : d ≤ n) :
    d * (bound d (2^n) * 2^n) ≤ 2^(n^7) := by
  refine (Nat.mul_le_mul (hd.trans Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul_right _ (bound_le hn hd (le_refl (2^n))))).trans ?_
  rw [← pow_add,← pow_add,show n^7 = n^2*n^5 by ring]
  have ht : n ≤ n^5 := Nat.le_self_pow (by decide) _
  have hf : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
  exact Nat.pow_le_pow_right (by decide)
    ((by omega : n+(n^5+n) ≤ 4*n^5).trans (Nat.mul_le_mul_right _ hf))

variable {A : ι → Fin d → ℤ} (p : Pivot A (2^n))

def coefficients (z : Fin d → ℤ) : Fin p.k → ℚ :=
  (p.D : ℚ)⁻¹ • rat (p.coeff z)

theorem small_coeff (hn : 2 ≤ n) (hd : d ≤ n) (z : Fin d → ℤ)
    (hz : ∀ i, (z i).natAbs ≤ 2^n) :
    SmallVec (2^(n^5)) (coefficients p z) := by
  have h := bound_le hn hd (le_refl (2^n))
  exact ⟨p.D,p.coeff z,p.D_pos,p.D_le.trans (height_le_bound.trans h),
    fun i => (p.coeff_le z hz i).trans h,smul_inv_smul₀ p.D_ne _⟩

omit [Module ℚ V] in
theorem eval_projection (Z : Fin d → V) (z : Fin d → ℤ) :
    ev Z (p.proj *ᵥ z) =
      p.D • ev Z z - ∑ i, p.coeff z i • ev Z (A (p.row i)) := by
  rw [p.proj_mulVec]
  simp only [ev,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,mul_smul,
    Matrix.vecMul_apply,dotProduct,sum_smul,smul_sum,sum_sub_distrib]
  simp only [natCast_zsmul]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => p.coeff z i • p.R.col j i • Z j)]
  rfl

def residual (Z : Fin d → V) (z : Fin d → ℤ) : V :=
  ∑ i, coefficients p z i • ev Z (A (p.row i))

theorem split (Z : Fin d → V) (z : Fin d → ℤ) :
    ev Z z = residual p Z z + (p.D : ℚ)⁻¹ • ev Z (p.proj *ᵥ z) := by
  rw [eval_projection,smul_sub,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ p.D_ne]
  have he : residual p Z z = (p.D : ℚ)⁻¹ • ∑ i, p.coeff z i • ev Z (A (p.row i)) := by
    simp only [residual, coefficients, Pi.smul_apply, smul_eq_mul, rat, mul_smul,
      Int.cast_smul_eq_zsmul, smul_sum]
  rw [he]
  abel

theorem residual_box (hn : 2 ≤ n) (hd : d ≤ n) (P : Fin k → V) (Z : Fin d → V)
    (hb : ∀ i, RBox n P (ev Z (A i))) (z : Fin d → ℤ) (hz : ∀ i, (z i).natAbs ≤ 2^n) :
    RBox (n^35) P (residual p Z z) := by
  have h5 : n ≤ n^5 := Nat.le_self_pow (by decide) _
  have hr : ∀ i, Network.Box (2^(n^5)) P (ev Z (A (p.row i))) :=
    fun i => (hb (p.row i)).mono h5
  have h : RBox ((n^5)^5) P (residual p Z z) :=
    box_combo_bits (hn.trans h5) (p.le.trans (hd.trans h5)) (small_coeff p hn hd z hz) hr
  rw [← pow_mul] at h
  exact h.mono (Nat.pow_le_pow_right (by omega) (by decide))

theorem image_box (Z : Fin d → V) (u : X → Fin d → ℤ)
    (q : Pivot u M) (c : ℚ) (x : X) :
    ∀ b : ℕ, bound d M ≤ 2^b →
      IBox b (fun i => (c * (q.D : ℚ)⁻¹) • ev Z (u (q.row i))) (c • ev Z (u x)) := by
  intro b hb
  refine ⟨q.coeff (u x),fun i => (q.coeff_le _ (q.entries x) i).trans hb,?_⟩
  have he : q.D • ev Z (u x) = ∑ i, q.coeff (u x) i • ev Z (u (q.row i)) :=
    q.reconstruct_list Z _ (Submodule.subset_span (Set.mem_range_self x))
  have he' := congrArg (fun y : V => (c * (q.D : ℚ)⁻¹) • y) he
  rw [← Nat.cast_smul_eq_nsmul ℚ, mul_smul, inv_smul_smul₀ q.D_ne, smul_sum] at he'
  refine he'.trans (sum_congr rfl ?_)
  exact fun _ _ => smul_comm _ _ _

end Rank

open Rank

theorem mixed_recovery (hn : 2 ≤ n) (hd : d ≤ n) (_hk : k ≤ n)
    (P : Fin k → V) (Z : Fin d → V) (A : ι → Fin d → ℤ) (z : X → Fin d → ℤ)
    (_hA : ∀ i j, (A i j).natAbs ≤ 2^n)
    (hb : ∀ i, RBox n P (ev Z (A i))) (hz : ∀ x j, (z x j).natAbs ≤ 2^n)
    (p : Pivot A (2^n)) :
    ∃ r ≤ finrank ℚ (Submodule.span ℚ (Set.range (fun x => rat (p.proj *ᵥ z x)))),
      ∃ W : Fin r → V, ∀ x, ∃ v w, ev Z (z x) = v+w ∧
        RBox (n^35) P v ∧ IBox (n^35) W w := by
  let u := fun x => p.proj *ᵥ z x
  have hu (x j) : (u x j).natAbs ≤ 2^(n^7) :=
    (p.proj_vec_le _ (hz x) j).trans (projected_bound hn hd)
  obtain ⟨q⟩ := exists_pivot u hu
  let c := (p.D : ℚ)⁻¹
  let W := fun i => (c * (q.D : ℚ)⁻¹) • ev Z (u (q.row i))
  have h7 : n ≤ n^7 := Nat.le_self_pow (by decide) _
  have hl : bound d (2^(n^7)) ≤ 2^(n^35) := by
    rw [show n^35 = (n^7)^5 by ring]
    exact bound_le (hn.trans h7) (hd.trans h7) le_rfl
  refine ⟨q.k,q.rank_eq.le,W,fun x => ⟨residual p Z (z x),c • ev Z (u x),
    Rank.split p Z _,residual_box p hn hd P Z hb (z x) (hz x),?_⟩⟩
  exact image_box Z u q c x _ hl

#print axioms Rank.residual_box
#print axioms Rank.image_box
#print axioms mixed_recovery
end Cyclic.Short
end
