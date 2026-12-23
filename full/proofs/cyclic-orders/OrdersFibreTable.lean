import OrdersFibreGlue

/-! Choose all graph precisions and prime thresholds before the function
is given. There is no monotonicity requirement on the prime cutoffs. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

variable {n a c : ℕ} {D : Geometry} {T : Family}

def graphBits (k : ℕ) := 9 * 2^(2^(k-1)+k) + (1 + 2 * 2^k)

lemma graphBits_pos (k : ℕ) : 1 ≤ graphBits k := by unfold graphBits; omega

lemma bit_add (i j : ℕ) : bit (i+j) = bit i * bit j := rate_mul 2 i j

lemma graph_precision (k : ℕ) (hn : 1 ≤ n) :
    bit (n*graphBits k) ≤ liftFloor k (bit n) := by
  have hs : bit (n*9) ≤ bit n ^ 3 / 64 := by
    apply (bit_mono (show n*3+6 ≤ n*9 by omega)).trans
    rw [bit_add,← bit_pow,show bit 6 = 1/64 by norm_num [bit]]
    exact le_of_eq (by ring)
  have he : bit (1+2*2^k) ≤ 1/(2*3^(2^k)) := by
    rw [bit,pow_add,pow_one,pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num))
  unfold graphBits
  rw [Nat.mul_add, ← Nat.mul_assoc, bit_add, ← bit_pow, liftFloor,deltaGraph,div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_left₀ (bit_pos _).le hs _)
    ((bit_mono (Nat.le_mul_of_pos_left _ hn)).trans he) (bit_pos _).le
      (pow_nonneg (le_trans (bit_pos _).le hs) _)

theorem collision_cutoff (hr : 1 ≤ r) (n : ℕ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → collisionOK p r n := by
  have hd : 0 < deltaGraph (r+1) (bit n) / 2 := by
    have := bit_pos n
    unfold deltaGraph
    positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((Nat.choose (2^(r+1)) 2:ℝ)/(deltaGraph (r+1) (bit n)/2))
  refine ⟨max 1 N,fun p hp => ?_⟩
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (max_le_iff.mp hp).1
  have hb : (N:ℝ) ≤ (p:ℝ)^r :=
    (Nat.cast_le.mpr (max_le_iff.mp hp).2).trans (le_self_pow₀ hp' (by omega))
  unfold collisionOK
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hd).mp (hN.le.trans hb)

lemma stretch (hn : 2 ≤ n) (a : ℕ) : n*a ≤ n^(a+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _))

lemma enlarge (hn : 2 ≤ n) (a b : ℕ) : n^a * b ≤ n^(a+b) := by
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _))

lemma bound_pow (hn : 2 ≤ n) {a b : ℕ} (h : a ≤ b) : n^a ≤ n^b :=
  Nat.pow_le_pow_right (by omega) h

lemma ax_mono {h : d ≤ r} {E F : DistFn p (d+1) → Prop}
    (ha : AxisInput h E c n) (hρ : ∀ ρ, E ρ → F ρ) : AxisInput h F c n := by
  intro i A ξ q hq hc
  obtain ⟨B,hB,hb,hs⟩ := ha i A ξ q hq hc
  refine ⟨B,hB,hb,fun t ht => ?_⟩
  obtain ⟨ρ,h₁,h₂⟩ := hs t ht
  exact ⟨ρ,hρ _ h₁,h₂⟩

theorem single_table (hr : 1 ≤ r) (h : GeometryAt r D T) :
    ∃ C a : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
      ∀ {p d : ℕ} [Fact (Nat.Prime p)], P ≤ p → 1 ≤ d → ∀ hd : d ≤ r,
        AxisInput (p := p) hd (D (n^a)) C n ∧ collisionOK p r n := by
  obtain ⟨c,hc⟩ := h.descriptor
  let t := graphBits (r+1)
  refine ⟨t*c,(t+1)*c,fun n hn => ?_⟩
  obtain ⟨N,hN⟩ := hc (n*t) (hn.trans (Nat.le_mul_of_pos_right _ (graphBits_pos _)))
  obtain ⟨M,hM⟩ := collision_cutoff hr n
  refine ⟨max N M,?_⟩
  intro p d _ hp hd hd'
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hp
  refine ⟨?_,hM p h₂⟩
  intro i A ξ q hq ht
  obtain ⟨B,hB,hb,hs⟩ := hN (p := p) h₁ hd hd' i A ξ q hq
    ((graph_precision _ (by omega : 1 ≤ n)).trans ht)
  rw [Nat.mul_assoc] at hb
  refine ⟨B,hB,hb,fun u hu => ?_⟩
  obtain ⟨ρ,hρ,hl⟩ := hs u hu
  refine ⟨ρ,h.mono hρ ?_,hl⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (stretch hn t) _

theorem sweep_table (hr : 1 ≤ r) (h : GeometryAt r D T) :
    ∃ C a : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
      ∀ {p d : ℕ} [Fact (Nat.Prime p)], P ≤ p → 1 ≤ d → ∀ hd : d ≤ r,
      ∀ j < d+1, AxisInput (p := p) hd (D (n^a)) C (stage C n j) ∧
        collisionOK p r (stage C n j) := by
  obtain ⟨C,a,ha⟩ := single_table hr h
  refine ⟨C,(gain C ^ r + 1)*a,fun n hn => ?_⟩
  choose P hP using fun j => ha (stage C n j) (hn.trans (stage_ge _ _ _))
  refine ⟨(range (r+1)).sup P,?_⟩
  intro p d _ hp hd hd' j hj
  have h₀ : j ≤ r := by omega
  have hjp : P j ≤ p := (le_sup (f := P) (mem_range.mpr (Nat.lt_succ_of_le h₀))).trans hp
  obtain ⟨he,hc⟩ := hP j (p := p) hjp hd hd'
  refine ⟨ax_mono he (fun _ hρ => h.mono hρ ?_),hc⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((stage_mono h₀).trans (stretch hn (gain C ^ r))) _

#print axioms sweep_table
end Cyclic.Orders.Fibre
end
