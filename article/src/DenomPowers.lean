import DenomSeven

/-! Prime-power lists for rational coordinates. For vectors we allow any
index type, provided that a single local denominator is available. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Denom
open Counting Cube
set_option autoImplicit false

variable {J : Type}

/-- All positive powers of primes dividing a nonzero natural number. -/
def powers (d : ℕ) : Finset ℕ :=
  d.primeFactors.biUnion fun p =>
    (range (d.factorization p)).image fun k => p^(k+1)

theorem mem_powers {d n : ℕ} (hd : d ≠ 0) :
    n ∈ powers d ↔ ∃ p k : ℕ, p.Prime ∧ n = p^(k+1) ∧ n ∣ d := by
  constructor
  · intro hn
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact ⟨p,k,hpr,rfl,(hpr.pow_dvd_iff_le_factorization hd).mpr (mem_range.mp hk)⟩
  · rintro ⟨p,k,hp,rfl,h⟩
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,
      (dvd_pow_self p (Nat.succ_ne_zero k)).trans h, hd⟩
    exact mem_biUnion.mpr ⟨p,hmem,mem_image.mpr ⟨k,mem_range.mpr
      ((hp.pow_dvd_iff_le_factorization hd).mp h),rfl⟩⟩

theorem card_powers {d B : ℕ} (hd : 0 < d) (hb : d ≤ 2^B) :
    (powers d).card ≤ B := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ p ∈ d.primeFactors, d.factorization p := by
      apply sum_le_sum
      intro p _
      exact card_image_le.trans_eq (card_range _)
    _ ≤ B := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← prod_pow_eq_pow_sum]
      apply le_trans _ hb
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd.ne']
      apply prod_le_prod'
      exact fun p hp => Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _

#print axioms card_powers

/-- Missing a fixed prime power from the denominator is closed under
addition and subtraction. -/
def Misses (p k : ℕ) (x : ℚ) : Prop := ¬ p^(k+1) ∣ x.den

theorem Misses.of_lcm {p k : ℕ} (hp : p.Prime) {x y z : ℚ}
    (hx : Misses p k x) (hy : Misses p k y) (h : z.den ∣ x.den.lcm y.den) :
    Misses p k z := by
  intro hz
  have hu := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero x.den_ne_zero
    y.den_ne_zero)).mp (hz.trans h)
  rw [Nat.factorization_lcm x.den_ne_zero y.den_ne_zero, Finsupp.sup_apply,
    le_max_iff] at hu
  exact hu.elim (fun h₁ => hx ((hp.pow_dvd_iff_le_factorization x.den_ne_zero).mpr h₁))
    (fun h₂ => hy ((hp.pow_dvd_iff_le_factorization y.den_ne_zero).mpr h₂))

theorem Misses.add {p k : ℕ} {x y : ℚ} (hx : Misses p k x) (hy : Misses p k y)
    (hp : p.Prime) : Misses p k (x+y) :=
  Misses.of_lcm hp hx hy (Rat.add_den_dvd_lcm x y)

theorem Misses.sub {p k : ℕ} {x y : ℚ} (hx : Misses p k x) (hy : Misses p k y)
    (hp : p.Prime) : Misses p k (x-y) :=
  Misses.of_lcm hp hx hy (Rat.sub_den_dvd_lcm x y)

theorem Misses.integer {p k : ℕ} (hp : p.Prime) (z : ℤ) : Misses p k z := by
  intro h
  rw [Rat.den_intCast] at h
  exact hp.not_dvd_one ((dvd_pow_self p (Nat.succ_ne_zero k)).trans h)

theorem power_elsewhere (w : Idx → ℚ) (h : ∃ z : ℤ, alt w = (z : ℚ))
    {p k : ℕ} (hp : p.Prime) (hb : p^(k+1) ∣ (w base).den) :
    ∃ i : Idx, i ≠ base ∧ p^(k+1) ∣ (w i).den := by
  by_contra! hh
  have ha (i : Idx) (hi : i ≠ base) : Misses p k (w i) := hh i hi
  have hz : Misses p k (alt w) := by
    obtain ⟨z,hz⟩ := h
    rw [hz]
    exact Misses.integer hp z
  have h₁ := (ha (true,false,false) (by decide)).sub (ha (true,false,true) (by decide)) hp
  have h₂ := (ha (true,true,false) (by decide)).sub (ha (true,true,true) (by decide)) hp
  have h₃ := (ha (false,true,false) (by decide)).sub (ha (false,true,true) (by decide)) hp
  have hx := ((hz.add (h₁.sub h₂ hp) hp).add h₃ hp).add (ha (false,false,true) (by decide)) hp
  simp only [alt, sub_add_cancel] at hx
  exact hx hb

#print axioms power_elsewhere

/-- Keep exactly the powers that occur in at least one coordinate.
The auxiliary denominator d may contain extraneous factors. -/
def symbols (d : ℕ) (w : J → ℚ) : Finset ℕ :=
  (powers d).filter (fun n => ∃ j, n ∣ (w j).den)

theorem symbols_card {B d : ℕ} (w : J → ℚ) (hd : 0 < d) (hb : d ≤ 2^B) :
    (symbols d w).card ≤ B :=
  (card_filter_le _ _).trans (card_powers hd hb)

theorem mem_symbols {d n : ℕ} {w : J → ℚ} (hd : 0 < d) (hw : ∀ j, (w j).den ∣ d) :
    n ∈ symbols d w ↔ ∃ p k : ℕ, p.Prime ∧ n = p^(k+1) ∧ ∃ j, n ∣ (w j).den := by
  rw [symbols, mem_filter, mem_powers hd.ne']
  constructor
  · rintro ⟨⟨p,k,hp,he,_⟩,h⟩
    exact ⟨p,k,hp,he,h⟩
  · rintro ⟨p,k,hp,he,j,h⟩
    exact ⟨⟨p,k,hp,he,h.trans (hw j)⟩,j,h⟩

theorem symbols_elsewhere (d : Idx → ℕ) (w : Idx → J → ℚ)
    (hd : ∀ i, 0 < d i) (hw : ∀ i j, (w i j).den ∣ d i)
    (h : ∀ j, ∃ z : ℤ, alt (fun i => w i j) = (z : ℚ))
    (n : ℕ) (hn : n ∈ symbols (d base) (w base)) :
    ∃ i : Idx, i ≠ base ∧ n ∈ symbols (d i) (w i) := by
  obtain ⟨p,k,hp,rfl,j,hj⟩ := (mem_symbols (hd base) (hw base)).mp hn
  obtain ⟨i,hi,hh⟩ := power_elsewhere (fun i => w i j) (h j) hp hj
  exact ⟨i,hi,(mem_symbols (hd i) (hw i)).mpr ⟨p,k,hp,rfl,j,hh⟩⟩

#print axioms symbols_elsewhere

/-- Discard any unused out-of-range entries before taking the LCM. -/
def clips (B : ℕ) (T : Finset ℕ) := T.filter (fun n => 0 < n ∧ n ≤ 2^B)

def common (B : ℕ) (T : Finset ℕ) : ℕ := (clips B T).lcm id

theorem common_pos (B : ℕ) (T : Finset ℕ) : 0 < common B T := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  exact fun _ hn => (mem_filter.mp hn).2.1.ne'

theorem common_le (B : ℕ) (T : Finset ℕ) : common B T ≤ 2^(B*T.card) := by
  have hp : 0 < ∏ n ∈ clips B T, n :=
    prod_pos (fun _ hn => (mem_filter.mp hn).2.1)
  calc
    _ ≤ ∏ n ∈ clips B T, n := Nat.le_of_dvd hp
      (lcm_dvd fun _ hn => dvd_prod_of_mem id hn)
    _ ≤ ∏ _ ∈ clips B T, 2^B := prod_le_prod' (fun _ hn => (mem_filter.mp hn).2.2)
    _ ≤ _ := by
      rw [prod_const, pow_mul]
      exact Nat.pow_le_pow_right (by positivity) (card_filter_le _ _)

theorem common_dvd {d B : ℕ} {w : J → ℚ} (hd : 0 < d) (hb : d ≤ 2^B)
    (hw : ∀ j, (w j).den ∣ d) {T : Finset ℕ} (ht : symbols d w ⊆ T) (j : J) :
    (w j).den ∣ common B T := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  rintro p (_|k) hp hk
  · simp
  have hm : p^(k+1) ∈ T := ht ((mem_symbols hd hw).mpr ⟨p,k,hp,rfl,j,hk⟩)
  have hc : p^(k+1) ∈ clips B T := mem_filter.mpr
    ⟨hm,pow_pos hp.pos _,(Nat.le_of_dvd hd (hk.trans (hw j))).trans hb⟩
  exact dvd_lcm (f := id) hc

#print axioms common_pos
#print axioms common_le
#print axioms common_dvd

end Cyclic.Denom
end
