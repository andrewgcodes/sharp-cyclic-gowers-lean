import OrdersMomentsExactFourEvaluate

/-! One new frequency for each retained radix prefix. On the common
Bohr set every prefix is small as a real number before reduction. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {p d b : ℕ} [NeZero p] {δ : ℝ} {U : Fin d → ZMod p}

def Narrow (U : Fin d → ZMod p) (δ : ℝ) (T : Finset (ZMod p)) (x : ZMod p) :=
  Bohr U δ x ∧ ∀ y ∈ T, |center (y*x)| ≤ δ

def killed (U : Fin d → ZMod p) (δ : ℝ) (T : Finset (ZMod p)) : Submodule ℚ (Q d) where
  carrier := {z | ∀ x, Narrow U δ T x → ∑ i, z i * (gridLift U x i:ℚ) = 0}
  zero_mem' := by intro x _;simp
  add_mem' := by
    intro z y hz hy x hx
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hz x hx,hy x hx,add_zero]
  smul_mem' := by
    intro a z hz x hx
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hz x hx,mul_zero]

omit [NeZero p] in
lemma killed_mono : Monotone (killed U δ) := by
  intro S T h z hz x hx
  exact hz x ⟨hx.1,fun y hy => hx.2 y (h hy)⟩

lemma pair_bound {a z : Z d} {L : ℝ} (_hL : 0 ≤ L)
    (ha : ∀ i, (a i).natAbs ≤ b) (hz : ∀ i, |(z i:ℝ)| ≤ L) :
    |(pair a z:ℝ)| ≤ d * ((b:ℝ)*L) := by
  rw [pair,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i) : |((a i*z i:ℤ):ℝ)| ≤ (b:ℝ) * L := by
    rw [Int.cast_mul,abs_mul]
    apply mul_le_mul _ (hz i) (abs_nonneg _) (Nat.cast_nonneg _)
    simpa using (Nat.cast_le (α := ℝ)).mpr (ha i)
  simpa using (sum_le_sum (s := univ) fun i _ => h i)

lemma prefixes (U : Fin d → ZMod p) (hb : 1 ≤ b) (hd : 0 ≤ δ)
    (hsmall : ((d:ℝ)+1)*b*δ < 1/2) (N : ℕ) (a : Z d)
    (ha : ∀ i, (a i).natAbs < b^N) :
    ∃ T : Finset (ZMod p), T.card ≤ N ∧
      ∀ x, Narrow U δ T x → (pair a (gridLift U x):ℝ) = p * center (frequency U a*x) ∧
        |(pair a (gridLift U x):ℝ)| ≤ p * δ := by
  induction N generalizing a with
  | zero =>
    have he : a = 0 := by ext i; simpa using ha i
    subst a
    exact ⟨∅,by simp,fun x _ => by simp [frequency,pair];positivity⟩
  | succ N ih =>
    let q : Z d := fun i => (a i).tdiv b
    let v : Z d := fun i => (a i).tmod b
    have hq (i) : (q i).natAbs < b^N := by
      simp only [q,Int.natAbs_tdiv,Int.natAbs_natCast]
      exact (Nat.div_lt_iff_lt_mul hb).mpr ((ha i).trans_eq (pow_succ _ _))
    have hv (i) : (v i).natAbs ≤ b := by
      simp only [v,Int.natAbs_tmod,Int.natAbs_natCast]
      exact (Nat.mod_lt _ hb).le
    have he (z : Z d) : pair a z = (b:ℤ)*pair q z + pair v z := by
      simp only [pair,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← mul_assoc,← add_mul,show (b:ℤ)*q i + v i = a i
        from Int.mul_tdiv_add_tmod _ _]
    obtain ⟨T,hT,ht⟩ := ih q hq
    refine ⟨insert (frequency U a) T,(card_insert_le _ _).trans (by omega),?_⟩
    intro x hx
    have hqx := (ht x ⟨hx.1,fun y hy => hx.2 y (mem_insert_of_mem hy)⟩).2
    have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
    have hvx (i) : |(gridLift U x i:ℝ)| ≤ p*δ := by
      rw [gridLift,rep_real,abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (hx.1 i) hp.le
    have hmx : |(pair a (gridLift U x):ℝ)| < p/2 := by
      rw [he,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      apply (abs_add_le _ _).trans_lt
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply (add_le_add (mul_le_mul_of_nonneg_left hqx (Nat.cast_nonneg b))
        (pair_bound (by positivity) hv hvx)).trans_lt
      linarith only [mul_lt_mul_of_pos_left hsmall hp]
    have hcx := pair_center U a x hmx
    refine ⟨hcx,?_⟩
    rw [hcx,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hx.2 _ (mem_insert_self _ _)) hp.le

def rows (U : Fin d → ZMod p) (S : Finset (ZMod p)) (x : ↥S) := gridLift U x

def marker [Fact (Nat.Prime p)] {S : Finset (ZMod p)} (hx : ∃ x ∈ S, x ≠ 0)
    (hb : 1 ≤ b) (hd : 0 ≤ δ) (hsmall : ((d:ℝ)+1)*b*δ < 1/2) :
    Marker b (evalQ (rows U S)).ker (ZMod p) where
  space := killed U δ
  mono := killed_mono
  mark := by
    intro a ha N hN
    obtain ⟨T,hT,ht⟩ := prefixes U hb hd hsmall N a hN
    obtain ⟨x,hx,hx'⟩ := hx
    have hz : pair a (gridLift U x) = 0 := test_zero ha ⟨x,hx⟩
    have hf : frequency U a = 0 :=
      (mul_eq_zero.mp (by rw [← pair_cast,hz,Int.cast_zero] : frequency U a*x=0)).resolve_right hx'
    refine ⟨T,hT,?_⟩
    intro y hy
    have h := (ht y hy).1
    rw [hf,zero_mul,center_zero,mul_zero] at h
    have he : pair a (gridLift U y) = 0 := by exact_mod_cast h
    simp only [rat_apply]
    unfold pair at he
    exact_mod_cast he

#print axioms marker
end Saturate
end Cyclic.Orders.NearFour.Exact
end
