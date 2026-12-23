import OrdersDefs
import ShortRows
import DenomExactBox

/-! The final fixed minor of the bounded-coefficient theorem. All bounds
are on the integral coordinate side. The chosen rows come from the final
set itself, and the readout can have arbitrary rational coefficients. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} {n d R : ℕ}

theorem fixed_minor_basis (hn : 2 ≤ n) (hd : d ≤ n)
    (S : H → Prop) (f : H → Fin d → ℤ)
    (hf : ∀ x, S x → ∀ i, (f x i).natAbs ≤ 2^n)
    (hr : On (fun x => Short.rat (f x)) S R) :
    ∃ (r D : ℕ) (u : Fin r ↪ H) (v : Fin r ↪ Fin d),
      r ≤ R ∧ (∀ i, S (u i)) ∧
      LinearIndependent ℚ (fun i => Short.rat (f (u i))) ∧
      Submodule.span ℚ (Set.range (fun i => Short.rat (f (u i)))) =
        Submodule.span ℚ (Set.range (fun x : Subtype S => Short.rat (f x.val))) ∧
      D = (Matrix.of (fun i j => f (u i) (v j))).det.natAbs ∧
      0 < D ∧ D ≤ 2^(n^5) ∧ (r = 0 → D = 1) ∧
      ∀ x, S x → ∃ z : Fin r → ℤ, (∀ i, (z i).natAbs ≤ 2^(n^5)) ∧
        D • Short.rat (f x) = ∑ i, z i • Short.rat (f (u i)) := by
  let X := fun x : Subtype S => f x.val
  obtain ⟨p⟩ := Short.exists_pivot (B := 2^n) X (fun x => hf _ x.property)
  obtain ⟨W,hW,hr,hw⟩ := hr
  have hle : Submodule.span ℚ (Set.range (fun x => Short.rat (X x))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hw x.val x.property
  have hk : p.k ≤ R := p.rank_eq.le.trans ((Submodule.finrank_mono hle).trans hr)
  have hb := Short.bound_le hn hd (le_refl (2^n))
  refine ⟨p.k,p.D,p.row.trans (Function.Embedding.subtype S),p.col,hk,fun i => (p.row i).property,
    p.basis,p.span,rfl,p.D_pos,p.D_le.trans (Short.height_le_bound.trans hb),p.D_zero_rank,?_⟩
  intro x hx
  refine ⟨p.coeff (f x),fun i => (p.coeff_le _ (hf x hx) i).trans hb,?_⟩
  have he := p.reconstruct_vec (f x) (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
  simp only [Nat.cast_smul_eq_nsmul,Int.cast_smul_eq_zsmul] at he
  exact he

theorem fixed_minor (hn : 2 ≤ n) (hd : d ≤ n)
    (S : H → Prop) (f : H → Fin d → ℤ)
    (hf : ∀ x, S x → ∀ i, (f x i).natAbs ≤ 2^n)
    (hr : On (fun x => Short.rat (f x)) S R) :
    ∃ (r D : ℕ) (u : Fin r → H), r ≤ R ∧ 0 < D ∧ D ≤ 2^(n^5) ∧ (∀ i, S (u i)) ∧
      ∀ x, S x → ∃ z : Fin r → ℤ, (∀ i, (z i).natAbs ≤ 2^(n^5)) ∧
        D • Short.rat (f x) = ∑ i, z i • Short.rat (f (u i)) := by
  obtain ⟨r,D,u,_,hr,hs,_,_,_,hp,hb,_,hz⟩ := fixed_minor_basis hn hd S f hf hr
  exact ⟨r,D,u,hr,hp,hb,hs,hz⟩

theorem fixed_minor_readout [AddCommGroup V] [Module ℚ V] (hn : 2 ≤ n) (hd : d ≤ n)
    (S : H → Prop) (q : H → V) (z : H → Fin d → ℤ) (Y : (Fin d → ℚ) →ₗ[ℚ] V)
    (hz : ∀ x, S x → ∀ i, (z x i).natAbs ≤ 2^n)
    (he : ∀ x, S x → q x = Y (Short.rat (z x)))
    (hr : On (fun x => Short.rat (z x)) S R) :
    ∃ r ≤ R, ∃ (u : Fin r → H) (D : ℕ), (∀ i, S (u i)) ∧ 0 < D ∧ D ≤ 2^(n^5) ∧
      ∀ x, S x → Denom.Exact.IBox (n^5) (fun i => (D:ℚ)⁻¹ • q (u i)) (q x) := by
  obtain ⟨r,D,u,hr,hp,hb,hs,hw⟩ := fixed_minor hn hd S z hz hr
  refine ⟨r,hr,u,D,hs,hp,hb,fun x hx => ?_⟩
  obtain ⟨a,ha,hx'⟩ := hw x hx
  refine ⟨a,ha,?_⟩
  have h : D • q x = ∑ i, a i • q (u i) := by
    rw [he _ hx]
    simp only [fun i => he (u i) (hs i)]
    simpa only [map_nsmul,map_sum,map_zsmul] using congrArg Y hx'
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h
  have hh := congrArg (fun v => (D:ℚ)⁻¹ • v) h
  rw [inv_smul_smul₀ (by positivity : (D:ℚ) ≠ 0),smul_sum] at hh
  exact hh.trans (sum_congr rfl fun _ _ => smul_comm _ _ _)

#print axioms fixed_minor_basis
#print axioms fixed_minor
#print axioms fixed_minor_readout
end Cyclic.Orders.Return
end
