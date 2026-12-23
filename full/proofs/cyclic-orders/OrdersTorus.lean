import OrdersRank
import OrdersControlTorus
import OrdersPartnersPick
import OrdersDenomMixed
import OrdersShortProduct
import OrdersNetworkTorus
import OrdersGowersTorus

/-! Every fixed order on arbitrary tori. The same constants work
with an extra finite abelian factor, whose entire spectrum is kept. -/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory Module UnitAddTorus
open scoped Classical FiniteFactor
set_option autoImplicit false

theorem picks (J : ℕ) : Pick J := pick J (mixed_finite J (sparse (J+1)))

theorem dyadic (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ f : Torus d → ℂ,
      Measurable f → (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖avg (haar d) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), finrank ℚ W ≤ C*n^C ∧ eps (C*n) ≤ rationalMass f W := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨C,hc,H⟩ := ordinary r (fun j _ => picks j)
  refine ⟨C,hc,?_⟩
  intro n d hn f hf hb he
  obtain ⟨u,i,hi,hh⟩ := H hn (haar d) (samples_haar d) (AddMonoidHom.id (Torus d))
    measurable_id f hf hb he
  exact ⟨space i,(dim_space i).le.trans hi,hh.trans_eq (energy_mass i hf hb)⟩

theorem dyadic_continuous (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ f : Torus d → ℂ,
      Continuous f → (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖avg (haar d) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), finrank ℚ W ≤ C*n^C ∧ eps (C*n) ≤ rationalMass f W := by
  obtain ⟨C,hc,H⟩ := dyadic s hs
  exact ⟨C,hc,fun hn f hf => H hn f hf.measurable⟩

theorem dyadic_product (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ {B : Type} [AddCommGroup B] [Fintype B]
      [MeasurableSpace B] [MeasurableSingletonClass B] (f : Torus d × B → ℂ),
      Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      eps n ≤ ‖avg ((haar d).prod (finiteHaar B)) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), finrank ℚ W ≤ C*n^C ∧
        eps (C*n) ≤ ∫ y, rationalMass (fun x => f (x,y)) W ∂finiteHaar B := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨C,hc,H⟩ := ordinary r (fun j _ => picks j)
  refine ⟨C,hc,?_⟩
  intro n d hn B _ _ _ _ f hf hb he
  have hm : Measurable (AddMonoidHom.inl (Torus d) B) := measurable_id.prodMk measurable_const
  obtain ⟨u,i,hi,hh⟩ := H hn _ (samples_product d B) _ hm f hf hb he
  exact ⟨space i,(dim_space i).le.trans hi,hh.trans_eq (prod_mass (finiteHaar B) i hf hb)⟩

#print axioms picks
#print axioms dyadic
#print axioms dyadic_product
end Cyclic.Orders.Toral
end
