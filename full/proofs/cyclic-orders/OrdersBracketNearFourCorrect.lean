import OrdersBracketNearFourResidue

/-! The residue subgroup index gives one multiplier for every vector.
The cost of correcting wraps depends on the ratios of the desired
widths to the periods, never on the absolute size of the periods. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

variable {d M : Fin r → ℕ} [∀ i, NeZero (d i)] {q H R : ℕ}

lemma correction {z y : Coeff r} (hq : q ≤ B) (hM : ∀ i, M i ≤ R * d i)
    (hz : ∀ i, |z i| ≤ (H:ℤ) * M i)
    (hy : ∀ i, |y i| ≤ ((2*B:ℕ):ℤ) * d i)
    (he : reduce d y = q • reduce d z) :
    ∃ c : Coeff r, (∀ i, |c i| ≤ ((B*H*R+2*B:ℕ):ℤ)) ∧
      q • z = y + (fun i => c i * d i : Coeff r) := by
  rw [← map_nsmul] at he
  have hd (i : Fin r) : (d i : ℤ) ∣ (q • z) i - y i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) ((q • z) i) (d i)).mp (congrFun he i)
  choose c hc using hd
  refine ⟨c,fun i => ?_,funext fun i => ?_⟩
  · have hdp : (0:ℤ) < d i := by exact_mod_cast NeZero.pos (d i)
    apply le_of_mul_le_mul_left _ hdp
    have ht : |(q • z) i| ≤ (d i:ℤ) * (B*H*R:ℕ) := by
      rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,Nat.abs_cast]
      calc
        _ ≤ (B:ℤ) * ((H:ℤ) * M i) := by gcongr; apply hz
        _ ≤ (B:ℤ) * ((H:ℤ) * (R*d i:ℕ)) := by gcongr; exact hM i
        _ = _ := by push_cast; ring
    rw [← abs_of_pos hdp,← abs_mul,← hc]
    refine (abs_sub _ _).trans ((add_le_add ht (hy i)).trans_eq ?_)
    rw [abs_of_pos hdp]; push_cast; ring
  · rw [Pi.add_apply]
    rw [mul_comm (c i),← hc]
    abel

variable {I : Type} [NeZero p] {Y : ZMod p → Vec r} {β : Fin r → Vec r} {tag : ZMod p → I}

theorem box_multiple (S : Finset (Box d)) (hs : Fintype.card (Box d) ≤ B * S.card)
    (hstep : ∀ x ∈ S, ∀ y ∈ S, AWord tag Y 1 (combine β (rep x - rep y)))
    (hwrap : ∀ i, AWord tag Y 1 ((d i : ℤ) • β i)) (hM : ∀ i, M i ≤ R * d i) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∀ H : ℕ, ∀ z : Coeff r, (∀ i, |z i| ≤ (H:ℤ)*M i) →
      AWord tag Y (2*B+r*(B*H*R+2*B)) (q • combine β z) := by
  obtain ⟨q,hq,hb,hm⟩ := multiple S hs
  refine ⟨q,hq,hb,fun H z hz => ?_⟩
  obtain ⟨l,hl,he⟩ := hm (reduce d z)
  obtain ⟨y,hy,hyb,hw⟩ := lift_path hstep l
  obtain ⟨c,hc,heq⟩ := correction hb hM hz
    (fun i => (hyb i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
      (Nat.cast_nonneg _))) (hy.trans he)
  rw [← map_nsmul,heq,map_add]
  apply (hw.mono hl).add
  rw [combine_apply]
  simpa only [smul_smul] using AWord.sum hwrap hc

#print axioms correction
#print axioms box_multiple
end ShortGrid
end Cyclic.Orders.NearFour
end
