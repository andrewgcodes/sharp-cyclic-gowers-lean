import OrdersCoefficientsCharge
import OrdersCoefficientsEscape
import OrdersNetworkNear
import OrdersPartnersEvents
import OrdersGowersCompletion
import OrdersDescentChord

/-! A single bounded exponent for sparse polynomial data, over arbitrary
finite abelian domains and with no finiteness assumption on the target. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Near
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω V : Type} [Fintype Ω] [AddCommGroup V] {k d n b : ℕ}

lemma order_log {x : V} (h : ∃ m : ℕ, 0 < m ∧ m ≤ 2^b ∧ m • x = 0) :
    addOrderOf x ≠ 0 ∧ Real.log (addOrderOf x) ≤ Real.log (2^b) := by
  obtain ⟨m,hp,hb,he⟩ := h
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  have hn : addOrderOf x ≠ 0 := fun h => hp.ne' (zero_dvd_iff.mp (h ▸ hd))
  exact ⟨hn,Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_of_dvd hp hd).trans hb)⟩

lemma log_bits {D : ℕ} (hD : D ≠ 0) (hh : eps n * Real.log D ≤ Real.log (2^b)) :
    D ≤ 2^(2^n*b) := by
  rw [eps,one_div,inv_mul_le_iff₀ (by positivity),Real.log_pow] at hh
  have h := (Real.log_le_log_iff (by positivity : (0:ℝ) < D)
    (by positivity : (0:ℝ) < 2^(2^n*b))).mp (by
      rw [Real.log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
      exact hh)
  exact_mod_cast h

def exponentBits (k : ℕ) := 2^(k+(k+1+4*2^k+1))

theorem common_exponent (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n b : ℕ} {H V : Type}
      [AddCommGroup H] [Fintype H] [AddCommGroup V] (A : H → Prop) (q : H → V),
      (∀ x, A x → ∃ m : ℕ, 0 < m ∧ m ≤ 2^b ∧ m • q x = 0) →
      eps n ≤ Cube.pr (exactCube (d := k+1) A q) →
      ∃ (S : H → Prop) (D : ℕ), (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧
        0 < D ∧ D ≤ 2^(exponentBits k*b) ∧ ∀ x, S x → D • q x = 0 := by
  let d := k+1+4*2^k
  obtain ⟨c,hc,hfull⟩ := completion_power (k+1) d (Nat.le_add_right _ _)
  refine ⟨2*(2*c),by omega,?_⟩
  intro n b H V _ _ _ A q hq h
  have ha := (pow_le_pow_left₀ (eps_pos n).le h c).trans (hfull A q)
  rw [← eps_pow,Nat.mul_comm n c] at ha
  obtain ⟨ν,hs,hkl,hstar⟩ := optimize d (full (k+1) A q) ha
  have hkl' : ν.KL (Law.unif _) ≤ ((2*c:ℕ):ℝ)*n := by
    push_cast at hkl ⊢
    exact hkl.trans (by rw [mul_assoc])
  let ρ := ν.prod (Law.unif (Word d))
  let f := fun z : Params d H × Word d => q (slot z.2 z.1)
  have ht : ∀ z, 0 < ρ.mass z → addOrderOf (f z) ≠ 0 ∧
      Real.log (addOrderOf (f z)) ≤ Real.log (2^b) := by
    rintro ⟨x,w⟩ hx
    unfold ρ at hx
    rw [Law.prod_mass] at hx
    exact order_log (hq _ ((hs x (pos_of_mul_pos_left hx (Law.nn _ _))).1 w))
  obtain ⟨D,hD,hb,he⟩ := lcm_log ρ f ht
    (pay_multiple hstar (show 4*2^k ≤ d from Nat.le_add_left _ _) q (fun x hx => (hs x hx).2))
  refine ⟨fun x => 0 < (ν.map (slot ∅)).mass x,D,?_,slot_support (slot_uniform ∅) hkl',
    Nat.pos_of_ne_zero hD,log_bits hD hb,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (ν.map_support _ _).mp hx
    exact (hs y hy).1 ∅
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (ν.map_support _ _).mp hx
    apply he (y,∅)
    rw [Law.prod_mass]
    exact mul_pos hy (Law.unif_positive _)

#print axioms common_exponent
end Cyclic.Orders.Coefficients
end
