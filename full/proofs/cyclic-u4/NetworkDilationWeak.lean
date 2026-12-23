import NetworkDilationProject
import ShortRows

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable [Module ℚ V] {A : Finset H}

lemma weak_bound (hn : 2 ≤ n) (hd : d ≤ n) :
    d * (Short.bound d ((6*2^n+3)*(2^n+2^n)) * 2^n) ≤ 2^(n^22) := by
  have ht : 6*2^n+3 ≤ (2:ℕ)^4*2^n := by
    have : 0 < (2:ℕ)^n := by positivity
    omega
  have h₄ : n ≤ n^4 := Nat.le_self_pow (by decide) _
  have h : (6*2^n+3)*(2^n+2^n) ≤ 2^(n^4) := by
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [← mul_two,← pow_succ,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h₀ : 8 ≤ n^3 := Nat.pow_le_pow_left hn 3
    rw [pow_succ]
    exact (show 4+n+(n+1) ≤ 8*n by omega).trans (Nat.mul_le_mul_right _ h₀)
  have hb := Short.bound_le (hn.trans h₄) (hd.trans h₄) h
  apply (Nat.mul_le_mul (hd.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ hb)).trans
  rw [← pow_mul,← pow_add,← pow_add]
  have h₁ : n ≤ n^20 := Nat.le_self_pow (by decide) _
  exact Nat.pow_le_pow_right (by decide)
    (plus_bound hn (Nat.le_self_pow (by decide : 21 ≠ 0) n) (plus_bound hn le_rfl h₁))

lemma integral_word {x : Q d} (D : Read d V) (hx : Integral x) (hb : Bound n x) :
    Word n (fun i => D (Pi.single i 1)) (D x) := by
  obtain ⟨c,rfl⟩ := integral_vec hx
  refine ⟨c,bound_rat_iff.mp hb,?_⟩
  have h : (∑ i, (rat c i) • (Pi.single i (1:ℚ) : Q d)) = rat c := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one]
    exact univ_sum_single _
  exact (congrArg D h.symm).trans (by simp only [map_sum,map_zsmul,rat,Int.cast_smul_eq_zsmul,ev])

/-- A reciprocal-moderate atom yields a single integral box on the original
number of coordinates. The readout needs no height bound. -/
theorem weakrows (hn : 2 ≤ n) (hd : d ≤ n) (hp : Nat.Prime p) (ht : 2^n < p)
    (hann : ∀ x : H, p^e • x = 0)
    (z : H → Q d) (D : Read d V) (hz : ∀ x i, |z x i| ≤ (2:ℚ)^n)
    (hdef : ∀ x y i, ∃ a : ℤ, Cube.defect z x y i = (a:ℚ))
    (ha : Fintype.card H ≤ 2^n * A.card) {v : V} (hf : ∀ x ∈ A, D (z x) = v) :
    ∃ W : Fin d → V, ∀ x, Word (2^(n^22)) W (D (z x)) := by
  obtain ⟨a,h₀⟩ := card_pos.mp (dense_pos ha)
  obtain ⟨M,D',hm,he,h⟩ := fibre_projection hp hann ht D (2^n)
  have hb (x : H) : Bound ((2^n:ℕ):ℚ) (z x) := by push_cast; exact hz x
  have hχ := h (Short.Lift.reduce z hdef) z A a h₀ ha
    (fun x hx => (hf x hx).trans (hf _ h₀).symm) (fun x _ => hb x) (fun _ _ => rfl)
  refine ⟨fun i => D' (Pi.single i 1),?_⟩
  intro x
  rw [he,LinearMap.comp_apply]
  apply integral_word
  · rw [Integral,res_mapQ]
    exact DFunLike.congr_fun hχ x
  · apply (mapQ_bound hm (hb x)).mono
    exact_mod_cast weak_bound hn hd

#print axioms weakrows

end Cyclic.Network.Dilation
end
