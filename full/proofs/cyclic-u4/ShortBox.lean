import Short
import NetworkDefs

/-! Rational boxes on a fixed list. The dimension of the target and
the heights of the columns are irrelevant in all estimates. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short
open Network
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] {k d M N n : ℕ}
variable {W : Fin k → V} {x y : V}

theorem box_mono (h : Box M W x) (hle : M ≤ N) : Box N W x := by
  obtain ⟨q,c,hq,hq',hc,he⟩ := h
  exact ⟨q,c,hq,hq'.trans hle,fun j => (hc j).trans hle,he⟩

theorem box_zero (h : 0 < M) (W : Fin k → V) : Box M W 0 :=
  ⟨1,0,Nat.one_pos,h,fun _ => by simp,by simp [ev]⟩

theorem box_neg (h : Box M W x) : Box M W (-x) := by
  obtain ⟨q,c,hq,hq',hc,he⟩ := h
  refine ⟨q,-c,hq,hq',fun j => by simpa using hc j,?_⟩
  rw [smul_neg,he]
  simp [ev]

theorem box_add (hx : Box M W x) (hy : Box N W y) : Box (M*N+N*M) W (x+y) := by
  obtain ⟨p,a,hp,hp',ha,he⟩ := hx
  obtain ⟨q,b,hq,hq',hb,hf⟩ := hy
  refine ⟨p*q,fun j => (q : ℤ)*a j + (p : ℤ)*b j, Nat.mul_pos hp hq,
    (Nat.mul_le_mul hp' hq').trans (Nat.le_add_right _ _),?_,?_⟩
  · intro j
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, add_comm (M*N)]
    exact Nat.add_le_add (Nat.mul_le_mul hq' (ha j)) (Nat.mul_le_mul hp' (hb j))
  · rw [smul_add, mul_smul p q y, mul_comm p q, mul_smul q p x, he,hf]
    simp only [ev,add_smul, sum_add_distrib, mul_smul, natCast_zsmul,smul_sum]

theorem box_sub (hx : Box M W x) (hy : Box N W y) : Box (M*N+N*M) W (x-y) := by
  rw [sub_eq_add_neg]
  exact box_add hx (box_neg hy)

theorem box_binary_bound (hn : 2 ≤ n) : 2^n * 2^n + 2^n * 2^n ≤ 2^(n^3) := by
  rw [← pow_add, ← mul_two, ← pow_succ, pow_succ n 2]
  apply Nat.pow_le_pow_right (by decide)
  have h4 : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
  exact (show n+n+1 ≤ 4*n by omega).trans (Nat.mul_le_mul_right _ h4)

theorem box_add_bits (hn : 2 ≤ n) (hx : Box (2^n) W x) (hy : Box (2^n) W y) :
    Box (2^(n^3)) W (x+y) := box_mono (box_add hx hy) (box_binary_bound hn)

theorem box_sub_bits (hn : 2 ≤ n) (hx : Box (2^n) W x) (hy : Box (2^n) W y) :
    Box (2^(n^3)) W (x-y) := box_mono (box_sub hx hy) (box_binary_bound hn)

theorem box_bits_mono (h : Box (2^M) W x) (hle : M ≤ N) : Box (2^N) W x :=
  box_mono h (Nat.pow_le_pow_right (by decide) hle)

theorem SmallVec.bits_mono {c : Fin d → ℚ} (h : SmallVec (2^M) c) (hle : M ≤ N) :
    SmallVec (2^N) c := h.mono (Nat.pow_le_pow_right (by decide) hle)

theorem box_column (h : 0 < M) (W : Fin k → V) (i : Fin k) : Box M W (W i) := by
  refine ⟨1,Pi.single i 1,Nat.one_pos,h,?_,?_⟩
  · intro j
    rw [Pi.single_apply]
    split <;> omega
  · simp [ev, Pi.single_apply, ite_smul]

theorem box_embed {U : Fin d → V} (e : Fin k ↪ Fin d) (he : ∀ i, U (e i) = W i)
    (h : Box M W x) : Box M U x := by
  obtain ⟨q,c,hq,hq',hc,heq⟩ := h
  let c' := Function.extend e c (fun _ => 0)
  have e₁ (i) : c' (e i) = c i := e.injective.extend_apply _ _ _
  have e₀ (j) (hj : j ∉ Set.range e) : c' j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨q,c',hq,hq',?_,heq.trans ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [e₁]
      exact hc i
    · simp [e₀ _ hj]
  · apply Fintype.sum_of_injective e e.injective
    · intro j hj
      rw [e₀ _ hj, zero_smul]
    · intro i
      rw [e₁, he]

variable [Module ℚ V]

theorem box_eval {c : Fin k → ℚ} (hc : SmallVec M c) (W : Fin k → V) :
    Box M W (∑ i, c i • W i) := by
  obtain ⟨q,z,hq,hq',hz,he⟩ := hc
  refine ⟨q,z,hq,hq',hz,?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : (q : ℚ) * c j = z j := congrFun he j
  rw [smul_smul,h,Int.cast_smul_eq_zsmul]

/-- Flatten a rational combination of boxes, multiplying denominators
over the input coordinates only. -/
theorem box_combo {c : Fin d → ℚ} (hc : SmallVec M c) {f : Fin d → V}
    (hf : ∀ i, Box N W (f i)) :
    Box (N^d * M + d * (N^d * M * N)) W (∑ i, c i • f i) := by
  obtain ⟨q,z,hq,hq',hz,he⟩ := hc
  unfold Box at hf
  choose p w hp hp' hw hf' using hf
  let D := ∏ i, p i
  let a := fun i => ((D / p i : ℕ) : ℤ) * z i
  have hD : 0 < D := Finset.prod_pos fun i _ => hp i
  have hD' : D ≤ N^d := by simpa using Finset.prod_le_prod' (s := univ) (fun i _ => hp' i)
  have hdiv (i) : p i ∣ D := Finset.dvd_prod_of_mem p (mem_univ i)
  refine ⟨D*q,fun j => ∑ i, a i * w i j,Nat.mul_pos hD hq,
    (Nat.mul_le_mul hD' hq').trans (Nat.le_add_right _ _),?_,?_⟩
  · intro j
    refine le_trans (sum_bound _ (B := N^d * M * N) ?_) (Nat.le_add_left _ _)
    intro i
    dsimp only [a]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.div_le_self _ _).trans hD') (hz i)) (hw i j)
  · have aux (i) : (D*q) • c i • f i = a i • ev W (w i) := by
      have hie : (q : ℚ) * c i = z i := congrFun he i
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ q, smul_smul, hie, Int.cast_smul_eq_zsmul,
        ← hf']
      dsimp only [a]
      rw [mul_smul, natCast_zsmul, smul_comm (z i) (p i), ← mul_smul,
        Nat.div_mul_cancel (hdiv i)]
    rw [Finset.smul_sum]
    simp_rw [aux]
    simp only [ev, Finset.sum_smul, mul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]

theorem combo_bound (hn : 2 ≤ n) (hd : d ≤ n) :
    (2^n)^d * 2^n + d * ((2^n)^d * 2^n * 2^n) ≤ 2^(n^5) := by
  have h : d ≤ 2^n := hd.trans Nat.lt_two_pow_self.le
  refine (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ h)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  have hm : n*d + n ≤ n + (n*d+n+n) := by omega
  refine (Nat.add_le_add (Nat.pow_le_pow_right (by decide) hm) (le_refl _)).trans ?_
  rw [← mul_two, ← pow_succ, show n^5 = n^3 * n^2 by ring]
  apply Nat.pow_le_pow_right (by decide)
  have h8 : 8 ≤ n^3 := Nat.pow_le_pow_left hn 3
  refine le_trans ?_ (Nat.mul_le_mul_right _ h8)
  nlinarith

theorem box_combo_bits (hn : 2 ≤ n) (hd : d ≤ n) {c : Fin d → ℚ}
    (hc : SmallVec (2^n) c) {f : Fin d → V} (hf : ∀ i, Box (2^n) W (f i)) :
    Box (2^(n^5)) W (∑ i, c i • f i) :=
  box_mono (box_combo hc hf) (combo_bound hn hd)

#print axioms box_embed
#print axioms box_eval
#print axioms box_combo_bits

end Cyclic.Short
end
