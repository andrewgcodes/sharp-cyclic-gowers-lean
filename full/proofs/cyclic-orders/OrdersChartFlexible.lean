import OrdersCatalogueRetain

/-! Reuse one chart for successive restrictions. Each pass
may take its own density exponent, with the global budgets
covering the largest of them. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B J n k : ℕ}

lemma width_mono (h : n ≤ k) : width n ≤ width k :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _

lemma flexible_cost (h : n ≤ k) :
    10*((width n+1)^5*Chart.scalar (2^k)) ≤ 2^(27*k+4) := by
  apply le_trans _ (width_cost k)
  have := width_mono h
  gcongr

lemma flexible_radius {H d : ℕ} (h : n ≤ k) (hd : d ≤ 2^k) :
    radius (Fin d) (width n) (Chart.scalar (2^k)) (2^(8*H)) ≤
      2^(12353*k+8*H+10) := by
  apply le_trans _ (radius_le hd)
  have := width_mono h
  rw [radius_eq,radius_eq]
  gcongr

end Cyclic.Orders.Joint.Catalogue
end
