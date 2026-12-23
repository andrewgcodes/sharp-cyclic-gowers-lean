import OrdersWeylGridInverse

/-! The asymmetric translated grid for the skew of a two-slot restriction
of any multilinear form. The input kernel, denominator and second radius
are chosen before the first precision z. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.WeylGrid
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open Test (vec)

/-- In (8) the form need not have bounded entries. For each precision z,
(9) holds with the same denominator bound and the same second radius. -/
theorem approx {a n L p m r : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
    {w : ZMod p → ℝ} (hw : Kernel (Fin.append γ χ) n L w) (hn : a+5 ≤ n) (hL : 2 ≤ L)
    (B : Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ) (c d : ZMod p → ℂ)
    (hc : ∀ t, ‖c t‖ ≤ 1) (hd : ∀ u, ‖d u‖ ≤ 1)
    (hb : eps a ≤ ‖𝔼 t, 𝔼 u, (w t:ℂ) * (w u:ℂ) * c t * d u *
      e (B (vec γ t) (vec γ u) - B (vec γ u) (vec γ t))‖)
    (z : ℕ) {t u : ZMod p} (ht : Bohr (Fin.append γ χ) (eps (L+(2*a+4)+z)) t)
    (hu : Bohr (Fin.append γ χ) (eps (L+(2*a+4))) u) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2^(2*a+4) ∧ ∃ b : ℤ,
      |(B (vec γ t) (vec γ u) - B (vec γ u) (vec γ t)) - b/(q:ℝ)| ≤ eps z := by
  have hζ : 0 < eps z := by unfold eps; positivity
  have hi : ((2^(2*a+4):ℕ):ℝ) ≤ ((2^(2*a+4+z):ℕ):ℝ) * eps z := by
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add _ _ z,eps]
    exact le_of_eq (by field_simp)
  have hρ : ((2^(2*a+4+z):ℕ):ℝ) * eps (L+(2*a+4)+z) ≤ eps L := by
    rw [Nat.add_assoc L,scale_bits]
  exact inverse hw hn hL (B-B.flip) c d hc hd hb (second_cost a) hζ hi hρ
    (scale_bits L _).le ht hu

#check approx
#print axioms approx
end Cyclic.Orders.NearFour.Exact.WeylGrid
end
