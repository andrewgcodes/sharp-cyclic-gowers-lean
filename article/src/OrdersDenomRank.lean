import OrdersDenomDefs

/-! Regard a rational-linear real functional as a scalar probe. Its
centered observations, weighted by the square root of the atom masses,
form a Euclidean subspace. At any one slot the probe is determined on
the rational support span by these observations and its single mean. -/

noncomputable section
namespace Cyclic.Orders.Whitening
open Finset Module
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {Ω H V : Type} [Fintype Ω] [AddCommGroup V] [Module ℚ V] {m R : ℕ}

abbrev ArraySpace (m : ℕ) (Ω : Type) [Fintype Ω] :=
  EuclideanSpace ℝ (Fin m × Ω)

variable (ν : Law Ω) (X : Fin m → Ω → H) (q : H → V)

def meanAt (i : Fin m) : (V →ₗ[ℚ] ℝ) →ₗ[ℝ] ℝ where
  toFun f := ν.avg fun ω => f (q (X i ω))
  map_add' _ _ := ν.avg_add _ _
  map_smul' t _ := ν.avg_smul t _

def sample : (V →ₗ[ℚ] ℝ) →ₗ[ℝ] ArraySpace m Ω where
  toFun f := WithLp.toLp 2 fun p : Fin m × Ω =>
    Real.sqrt (ν.mass p.2) * (f (q (X p.1 p.2)) - meanAt ν X q p.1 f)
  map_add' f g := by
    apply PiLp.ext
    rintro ⟨i,ω⟩
    simp only [PiLp.add_apply,LinearMap.add_apply,map_add]
    ring
  map_smul' t f := by
    apply PiLp.ext
    rintro ⟨i,ω⟩
    simp only [PiLp.smul_apply,LinearMap.smul_apply,map_smul,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem sample_apply (f : V →ₗ[ℚ] ℝ) (i : Fin m) (ω : Ω) :
    sample ν X q f (i,ω) =
      Real.sqrt (ν.mass ω) * (f (q (X i ω)) - meanAt ν X q i f) := rfl

abbrev rows := (sample ν X q).range
abbrev width := finrank ℝ (rows ν X q)

theorem recovered (i : Fin m) (f : V →ₗ[ℚ] ℝ) (hf : sample ν X q f = 0)
    (hm : meanAt ν X q i f = 0) (ω : Ω) (hω : 0 < ν.mass ω) : f (q (X i ω)) = 0 := by
  have hz : Real.sqrt (ν.mass ω) * (f (q (X i ω)) - meanAt ν X q i f) = 0 :=
    (sample_apply ν X q f i ω).symm.trans (by rw [hf]; rfl)
  rw [hm,sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.mpr hω).ne'

variable [Fintype H]

theorem active (i : Fin m) (x : H) (hx : 0 < (ν.map (X i)).mass x) :
    ∃ ω, 0 < ν.mass ω ∧ X i ω = x := by
  by_contra! h
  apply hx.not_ge
  rw [Law.mass_map]
  apply sum_nonpos
  intro ω _
  split
  next he => exact le_of_not_gt (fun hω => h ω hω he)
  next => exact le_rfl

theorem support_dual (i : Fin m) :
    On q (fun x => 0 < (ν.map (X i)).mass x) (width ν X q + 1) := by
  let S := {x | 0 < (ν.map (X i)).mass x}
  let W := Submodule.span ℚ (q '' S)
  have hw : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ
    ((Set.toFinite S).image q)
  refine ⟨W,hw,?_,fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩⟩
  obtain ⟨L,hL⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let E : (W →ₗ[ℚ] ℝ) →ₗ[ℝ] (V →ₗ[ℚ] ℝ) :=
    { toFun := fun f => f.comp L
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := (((sample ν X q).rangeRestrict).prod (meanAt ν X q i)).comp E
  have hi : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hs : sample ν X q (E f) = 0 := congrArg (fun z => (z.1 : rows ν X q).val) hf
    have hm : meanAt ν X q i (E f) = 0 := congrArg Prod.snd hf
    have ht : W ≤ (E f).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨ω,hω,rfl⟩ := active ν X i x hx
      exact recovered ν X q i (E f) hs hm ω hω
    apply LinearMap.ext
    intro w
    have hv : f (L (W.subtype w)) = 0 := ht w.property
    rw [show L (W.subtype w) = w from DFunLike.congr_fun hL w] at hv
    exact hv
  let b := Module.finBasis ℚ W
  let A : (Fin (finrank ℚ W) → ℝ) ≃ₗ[ℝ] (W →ₗ[ℚ] ℝ) := b.constr ℝ
  have hh := LinearMap.finrank_le_finrank_of_injective
    (f := P.comp A.toLinearMap) (hi.comp A.injective)
  rw [finrank_pi,Fintype.card_fin,finrank_prod,finrank_self] at hh
  exact hh

#print axioms support_dual
end Cyclic.Orders.Whitening
end
