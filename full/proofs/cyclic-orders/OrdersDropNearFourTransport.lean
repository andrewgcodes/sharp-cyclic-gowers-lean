import OrdersDropNearFourExtract
import Mathlib.LinearAlgebra.FreeModule.PID

/-! An integer basis for the finitely many real columns and a large
finite product grid. The argument never needs to divide in a finite
group, or to extend a homomorphism from torsion to real scalars. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Extract
open U3.Short (Inside)

variable {I : Type} [Fintype I] {d e m n k : ℕ}

lemma integer_model (P : I → Fin d → ℝ) (W : Fin e → ℝ) :
    ∃ (m : ℕ) (L : Sharp.Z m →ₗ[ℤ] ℝ) (Q : I → Fin d → Sharp.Z m) (U : Fin e → Sharp.Z m),
      Function.Injective L ∧ (∀ i j, L (Q i j) = P i j) ∧ (∀ j, L (U j) = W j) := by
  let S := Set.range (fun x : I × Fin d => P x.1 x.2) ∪ Set.range W
  let Γ := Submodule.span ℤ S
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Module.Finite ℤ Γ := Module.Finite.span_of_finite ℤ hS
  let b := finBasis ℤ Γ
  let e := b.equivFun.symm
  let x (i : I) (j : Fin d) : Γ :=
    ⟨P i j,Submodule.subset_span (Or.inl ⟨(i,j),rfl⟩)⟩
  let y (j) : Γ := ⟨W j,Submodule.subset_span (Or.inr ⟨j,rfl⟩)⟩
  refine ⟨_,Γ.subtype.comp e.toLinearMap,fun i j => e.symm (x i j),fun j => e.symm (y j),
    Γ.injective_subtype.comp e.injective,fun i j => ?_,fun j => ?_⟩
  · exact congrArg Γ.subtype (e.apply_symm_apply (x i j))
  · exact congrArg Γ.subtype (e.apply_symm_apply (y j))

def coeffs (d k : ℕ) : Finset (Fin d → ℤ) :=
  (U3.Short.box_finite ⊤ ((2:ℝ)^k)).toFinset

lemma coeff_mem {z : Fin d → ℤ} (h : ∀ j, (z j).natAbs ≤ 2^k) : z ∈ coeffs d k := by
  refine (U3.Short.box_finite _ _).mem_toFinset.mpr ⟨Submodule.mem_top,fun j => ?_⟩
  rw [← U3.Short.natAbs_real]
  exact_mod_cast h j

lemma modulus (Q : I → Fin d → Sharp.Z m) (U : Fin e → Sharp.Z m) (n k : ℕ) :
    ∃ p : ℕ, 0 < p ∧ ∀ i (z : Fin d → ℤ) (w : Fin e → ℤ), (∀ j, (z j : ℤ).natAbs ≤ 2^k) →
      (∀ j, (w j : ℤ).natAbs ≤ 2^k) →
      Inside ((p:ℝ)/2^n) (ev (Q i) z + ev U w) := by
  let J := I × ↥(coeffs d k) × ↥(coeffs e k) × Fin m
  let v := fun a : J => (ev (Q a.1) a.2.1.val + ev U a.2.2.1.val) a.2.2.2
  let M := univ.sup (fun a : J => (v a).natAbs)
  refine ⟨(M+1)*2^n,by positivity,fun i z w hz hw j => ?_⟩
  let a : J := (i,⟨z,coeff_mem hz⟩,⟨w,coeff_mem hw⟩,j)
  have h : (v a).natAbs ≤ M+1 := (le_sup (f:=fun a => (v a).natAbs) (mem_univ a)).trans
    (Nat.le_succ M)
  rw [←U3.Short.natAbs_real,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (by positivity)]
  exact Nat.cast_le.mpr h

def toGrid (p m : ℕ) : Sharp.Z m →ₗ[ℤ] Grid p m where
  toFun := red p
  map_add' := red_add p
  map_smul' := by
    intro a x
    ext i
    simp [red]

lemma map_ev {G H : Type} [AddCommGroup G] [AddCommGroup H] (L : G →ₗ[ℤ] H)
    (P : Fin d → G) (v : Fin d → ℤ) :
    L (ev P v) = ev (fun j => L (P j)) v := by
  simp [ev,map_sum]

lemma real_ev {L : Sharp.Z m →ₗ[ℤ] ℝ} {P : Fin d → ℝ} {Q : Fin d → Sharp.Z m}
    (h : ∀ j, L (Q j) = P j) (v : Fin d → ℤ) : L (ev Q v) = ev P v := by
  simp only [map_ev,h]

omit [Fintype I] in
lemma transport {b p : ℕ} {P : I → Fin d → ℝ} {W : Fin e → ℝ}
    {Q : I → Fin d → Sharp.Z m} {U : Fin e → Sharp.Z m}
    {L : Sharp.Z m →ₗ[ℤ] ℝ} (hi : Function.Injective L)
    (hQ : ∀ i j, L (Q i j) = P i j) (hU : ∀ j, L (U j) = W j)
    (hp : ∀ i (z : Fin d → ℤ) (w : Fin e → ℤ), (∀ j, (z j : ℤ).natAbs ≤ 2^k) → (∀ j, (w j : ℤ).natAbs ≤ 2^k) →
      Inside ((p:ℝ)/2^n) (ev (Q i) z + ev U w))
    {a : Fin (1+8*b) → I} {v : ℝ}
    (hv : ∀ i, ∃ x y, IBox k (P (a i)) x ∧ IBox k W y ∧ x+y=v) :
    ∃ z : Sharp.Z m, L z = v ∧ Inside ((p:ℝ)/2^n) z ∧
      ∀ i, ∃ x y, IBox k (fun j => red p (Q (a i) j)) x ∧
        IBox k (fun j => red p (U j)) y ∧ x+y=red p z := by
  have hh (i) : ∃ (z : Fin d → ℤ) (w : Fin e → ℤ), (∀ j, (z j : ℤ).natAbs ≤ 2^k) ∧ (∀ j, (w j : ℤ).natAbs ≤ 2^k) ∧
      L (ev (Q (a i)) z + ev U w) = v := by
    obtain ⟨_,_,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩,he⟩ := hv i
    exact ⟨z,w,hz,hw,by rw [map_add,real_ev (hQ _),real_ev hU,he]⟩
  obtain ⟨z,w,hz,hw,he⟩ := hh ⟨0,by omega⟩
  refine ⟨_,he,hp _ _ _ hz hw,fun i => ?_⟩
  obtain ⟨u,r,hu,hr,her⟩ := hh i
  refine ⟨_,_,⟨u,hu,rfl⟩,⟨r,hr,rfl⟩,?_⟩
  rw [←hi (her.trans he.symm)]
  exact (show toGrid p m (ev (Q (a i)) u + ev U r) =
      ev (fun j => red p (Q (a i) j)) u + ev (fun j => red p (U j)) r by
    rw [map_add,map_ev,map_ev]; rfl).symm

end Extract
end Cyclic.Orders.NearFour
end
