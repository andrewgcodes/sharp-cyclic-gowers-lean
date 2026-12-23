import OrdersFlagDefs
import OrdersLayersFlagCoefficients

/-! A homogeneous diagonal whose r-fold forward difference has
an affine constant and a linear part on the full lifted tuple. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset NearFour
open scoped Classical BigOperators
set_option autoImplicit false

def PrimitiveStatement (r : ℕ) : Prop :=
  ∀ {m k : ℕ} (T : Tensor r m),
    (∀ z (σ : Equiv.Perm (Fin r)), T (z ∘ σ) = T z) →
    ∀ vis act : Vec k →ₗ[ℝ] Vec m,
    ∃ P : MultilinearMap ℝ (fun _ : Fin (r+1) => Vec k) ℝ,
      ∀ h : Fin r → Vec k, ∃ c : ℝ, ∃ Λ : Vec k →ₗ[ℝ] ℝ,
        (∀ x, (∑ w : Word r, (-1:ℝ)^(r-w.card) * P (fun _ => x + ∑ i ∈ w, h i)) = c + Λ x) ∧
        ∀ x l, vis x = l → act x = l →
          Λ x = T (vis ∘ h) l - ∑ i : Fin r, ∑ I ∈ (univ.erase i).powerset,
            coeff I.card * skew T i l (act (h i))
              (fun j => if j ∈ I then act (h j) else vis (h j))

end Cyclic.Orders.Flag
end
