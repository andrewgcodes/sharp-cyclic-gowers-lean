import OrdersRecloseRetract

/-! Reclose a bounded real representative R onto
a prescribed vector Y modulo one, keeping its readout
exactly fixed. There is no height condition on Y. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k A t : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (M : ℝ)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj scalar_extension)


open Sharp (eps)

theorem correction (k A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {d : ℕ}, d ≤ A*t^k → ∀ n : ℕ,
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (χ : Vec d →ₗ[ℝ] V) (R Y : Vec d),
      (∀ l, Tube χ (eps n) l → ∃ m : ℤ, l R - l Y = m) →
      ∃ e : Vec d, χ e = χ R ∧ ‖e‖ ≤ ‖R‖ + d*2^(C*t^2+n) ∧ integral (e-Y) := by
  obtain ⟨C,hC,h⟩ := tube_round k A hA
  refine ⟨C,hC,?_⟩
  intro t ht d hd n V _ _ _ χ R Y hx
  obtain ⟨u,hu,hs,hi⟩ := h t ht hd n χ (R-Y) (fun l hl => by rw [map_sub];exact hx l hl)
  exact ⟨R-u,by rw [map_sub,hu,sub_zero],
    (norm_sub_le _ _).trans (add_le_add_right hs _),by rwa [sub_right_comm]⟩

theorem Retraction.replace {W : Submodule ℝ (Vec d)} (P : Retraction W)
    {H Q : Vec d} (hh : integral (H-Q))
    (l : Vec d →ₗ[ℝ] ℝ) (hl : ∀ x, integral x → x ∈ W → ∃ n : ℤ, l x = n) :
    ∃ m : ℤ, l H - l (P.P Q + (H-P.P H)) = m := by
  obtain ⟨hi,hw⟩ := P.image _ hh
  obtain ⟨m,hm⟩ := hl _ hi hw
  refine ⟨m,?_⟩
  rw [← hm,map_sub,map_sub,map_add,map_sub]
  abel

#print axioms correction
#print axioms Retraction.replace

end Cyclic.Orders.Joint.Reclose
end
