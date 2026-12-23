import OrdersCatalogueRestriction
import OrdersBracketNearFour

/-! The cutoff can be taken arbitrarily late. The scalar and
coefficient radii for the catalogue do not increase with it.
Long directions get dummy positions with zero displacement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}

def scalar (K : ℕ) := (K^2)^11

def side (K C : ℕ) (x : ℝ) :=
  if x ≤ radius C then stride (K^2) x else scalar K

def extent (K C : ℕ) (b : Fin r → Vec r) (i : Fin r) :=
  (K^2)^10 * side K C ‖b i‖

def shifts (K C : ℕ) (b : Fin r → Vec r) (i : Fin r) :=
  1000*r*(1000*r*(1000*r*side K C ‖b i‖))

theorem levels (b : Fin r → Vec r) (i : Fin r) :
    inner (Catalogue.narrow (shifts K C b)) i = side K C ‖b i‖ := by
  have hh : 0 < 1000*r := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (by have := i.isLt;omega))
  simp only [Catalogue.narrow,Rectify.inner,shifts,Fintype.card_fin,Nat.mul_div_cancel_left _ hh]

theorem cover (hK : 2 ≤ K) (b : Fin r → Vec r) (i : Fin r) :
    2*extent K C b i ≤ scalar K * inner (Catalogue.narrow (shifts K C b)) i := by
  rw [levels,extent,← mul_assoc,scalar,pow_succ' (K^2) 10]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hK.trans (Nat.le_self_pow (by decide) _)))

lemma fine (hK : 2 ≤ K) (hC : K^7 ≤ C) {x : ℝ} (hx : x ≤ radius C) :
    (scalar K:ℝ)*x ≤ radius (K^2) := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hc : (K:ℝ)^7 ≤ C := by exact_mod_cast hC
  have hp : 0 < (C:ℝ) := lt_of_lt_of_le (pow_pos (by linarith) _) hc
  apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (scalar K))).trans
  unfold radius scalar
  push_cast
  field_simp
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hc 5)
  rw [← pow_mul]
  exact pow_le_pow_right₀ hk (by decide)

lemma fine' (hK : 2 ≤ K) (hC : K^7 ≤ C) {x : ℝ} (hx : 0 < x) (hs : x ≤ radius C) :
    x ≤ radius (K^2) := by
  have h₀ : (1:ℝ) ≤ scalar K := by
    exact_mod_cast Nat.one_le_pow 11 (K^2) (Nat.one_le_pow 2 K (by omega))
  exact (le_mul_of_one_le_left hx.le h₀).trans (fine hK hC hs)

theorem wide (hK : 2 ≤ K) (hC : K^7 ≤ C) (hp : ∀ i, 0 < ‖b i‖) (i : Fin r) :
    scalar K ≤ inner (Catalogue.narrow (shifts K C b)) i := by
  rw [levels, side]
  split
  · rename_i he
    rw [stride,if_pos (fine' hK hC (hp i) he)]
    exact Nat.le_floor ((le_div_iff₀ (hp i)).mpr (fine hK hC he))
  exact le_rfl

#print axioms wide
end Cyclic.Orders.Joint.Chart
end
