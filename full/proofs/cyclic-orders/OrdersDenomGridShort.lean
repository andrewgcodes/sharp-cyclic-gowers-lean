import OrdersDenomGrid

/-! The logarithmic version of the simultaneous denominator lemma.
The finite grid can be restricted to a greedily chosen list of tuples.
This version is useful when the initial radius should shrink as little as
possible, in particular for general fixed order. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.DenomGrid
open Finset Function
open scoped Classical BigOperators
set_option autoImplicit false
variable {Q N : ℕ} {ζ : ℝ} {ι V X : Type}

theorem greedy (d : X → ℕ) (hp : ∀ x, 0 < d x) (hQN : Q < 2^N)
    (h : ∀ s : Finset X, s.card ≤ N → s.lcm d ≤ Q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∀ x, d x ∣ q := by
  by_contra hn
  have grow (n : ℕ) (hnN : n ≤ N) : ∃ s : Finset X, s.card ≤ n ∧ 2^n ≤ s.lcm d := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hs'⟩ := ih (by omega)
      have hs0 : 0 < s.lcm d := Nat.pos_of_ne_zero
        (lcm_ne_zero_iff.mpr fun x _ => (hp x).ne')
      have hex : ∃ x, ¬ d x ∣ s.lcm d := by
        by_contra! hx
        exact hn ⟨s.lcm d,hs0,h s (by omega),hx⟩
      obtain ⟨x,hx⟩ := hex
      have hd : s.lcm d ∣ (insert x s).lcm d :=
        lcm_dvd fun y hy => dvd_lcm (mem_insert_of_mem hy)
      have hzero : (insert x s).lcm d ≠ 0 :=
        lcm_ne_zero_iff.mpr fun y _ => (hp y).ne'
      obtain ⟨k,hk⟩ := hd
      have hk' : 2 ≤ k := by
        by_contra! hlt
        interval_cases k
        · exact hzero (by simpa using hk)
        · apply hx
          have hh : d x ∣ (insert x s).lcm d := dvd_lcm (mem_insert_self _ _)
          simpa only [hk,mul_one] using hh
      refine ⟨insert x s,(card_insert_le x s).trans (Nat.succ_le_succ hs),?_⟩
      rw [pow_succ,hk]
      exact Nat.mul_le_mul hs' hk'
  obtain ⟨s,hs,hs'⟩ := grow N le_rfl
  exact (not_le.mpr hQN) (hs'.trans (h s hs))

variable [Fintype ι] [AddCommMonoid V]

theorem uniform_short (F : (ι → V) → ℝ) (hF : Separate F)
    (P A : ι → V → Prop) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hN : Q ^ (2 ^ Fintype.card ι) < 2^N)
    (hinc : ∀ i v, A i v → P i v)
    (hsum : ∀ (i : ι) {Y : Type} (u : Y → V) (s : Finset Y), s.card ≤ N →
      (∀ j, A i (u j)) → P i (∑ j ∈ s, u j))
    (h : ∀ y, (∀ i, P i (y i)) → Near Q ζ (F y)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ (2 ^ Fintype.card ι) ∧
      ∀ y, (∀ i, A i (y i)) → ∃ a : ℤ, |(q:ℝ) * F y - a| ≤ q * ζ := by
  let D := {y : ι → V // ∀ i, A i (y i)}
  let d : D → ℕ := fun y => (rat Q ζ (F y.val)).den
  have hd : ∀ s : Finset D, s.card ≤ N → s.lcm d ≤ Q ^ (2 ^ Fintype.card ι) := by
    intro s hs
    let v : ↥s → ι → V := fun j => j.val.val
    have ht : ∀ b, Near Q ζ (F (cross v b)) := by
      intro b
      apply h
      intro i
      apply hsum i (fun j => v j i) (b i) _ (fun j => j.val.property i)
      exact (card_le_univ _).trans ((Fintype.card_coe s).le.trans hs)
    have hl : s.lcm d ∣ univ.lcm (fun j : ↥s => d j.val) := by
      apply Finset.lcm_dvd
      intro y hy
      exact Finset.dvd_lcm (mem_univ (⟨y,hy⟩ : ↥s))
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
      fun _ _ => Rat.den_ne_zero _)) hl).trans (cross_lcm F hF v hζ ht)
  obtain ⟨q,hq,hb,hq'⟩ := greedy d (fun _ => Rat.den_pos _) hN hd
  exact ⟨q,hq,hb,fun y hy => (h y fun i => hinc i _ (hy i)).scale (hq' ⟨y,hy⟩)⟩

variable {p m r : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}

theorem active_short (F : (ι → Vec m) → ℝ) (hF : Separate F) (W : ι → ℝ)
    (hN : 0 < N) (hQN : Q ^ (2 ^ Fintype.card ι) < 2^N)
    (hζ : 3 * ζ * (Q:ℝ)^3 < 1) (hW : ∀ i, 0 ≤ W i ∧ W i < 1/2)
    (h : ∀ y, (∀ i, smallActive γ χ (W i) (y i)) → Near Q ζ (F y)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ (2 ^ Fintype.card ι) ∧
      ∀ y, (∀ i, smallActive γ χ (W i / N) (y i)) →
        ∃ a : ℤ, |(q:ℝ) * F y - a| ≤ q * ζ := by
  refine uniform_short F hF (fun i => smallActive γ χ (W i))
    (fun i => smallActive γ χ (W i / N)) hζ hQN ?_ ?_ h
  · rintro i v ⟨y,ha,hb,he⟩
    have hle := div_le_self (hW i).1 (Nat.one_le_cast.mpr hN : 1 ≤ (N:ℝ))
    exact ⟨y,ha.mono hle,hb.mono hle,he⟩
  · intro i X u s hs hu
    exact small_sum s u hs hN (hW i).1 (hW i).2 hu

#print axioms greedy
open Sharp (eps)

/-- When Q is a power of two, the radius loss can be taken linear in
its bit length at each fixed arity. The accuracy exponent has no upper bound. -/
theorem active_dyadic (F : (ι → Vec m) → ℝ) (hF : Separate F) (W : ι → ℝ)
    (a z : ℕ) (hz : a*3+2 ≤ z) (hW : ∀ i, 0 ≤ W i ∧ W i < 1/2)
    (h : ∀ y, (∀ i, smallActive γ χ (W i) (y i)) → Near (2^a) (eps z) (F y)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ (a * 2 ^ Fintype.card ι) ∧
      ∀ y, (∀ i, smallActive γ χ (W i / ((a * 2 ^ Fintype.card ι + 1 : ℕ):ℝ)) (y i)) →
        ∃ b : ℤ, |(q:ℝ) * F y - b| ≤ q * eps z := by
  have hζ : 3 * eps z * ((↑(2^a : ℕ)):ℝ)^3 < 1 := by
    rw [eps,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    have hh : (2:ℝ)^(a*3+2) ≤ 2^z := pow_le_pow_right₀ (by norm_num) hz
    rw [pow_add] at hh
    have hp : (0:ℝ) < 2^(a*3) := by positivity
    field_simp
    linarith
  have hN : (2^a)^ (2 ^ Fintype.card ι) < (2:ℕ)^(a * 2 ^ Fintype.card ι + 1) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [pow_mul]
  exact active_short F hF W (Nat.succ_pos _) hN hζ hW h

#print axioms active_dyadic
#print axioms uniform_short
#print axioms active_short
end Cyclic.Orders.NearFour.Exact.DenomGrid
end
