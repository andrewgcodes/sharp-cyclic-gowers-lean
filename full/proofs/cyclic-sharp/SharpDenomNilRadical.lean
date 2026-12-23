import SharpDenomNilSelect

/-! Cost of extending the radical constraints from H × H to H × E.
This works for arbitrary bilinear forms, not just alternating ones. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

def codim (H : Submodule ℚ E) := finrank ℚ (E ⧸ H)

theorem codim_add (H : Submodule ℚ E) :
    codim H + finrank ℚ H = finrank ℚ E := H.finrank_quotient_add_finrank

theorem full_row_bound (H : Submodule ℚ E) (B : BilinForm ℚ E) :
    finrank ℚ (LinearMap.range (B.domRestrict H)) ≤ rankOn H B + codim H := by
  let f := B.domRestrict H
  have he : H.dualRestrict.comp f = B.restrict H := by
    ext x y
    rfl
  have hm := finrank_map_ker (LinearMap.range f) H.dualRestrict
  rw [← LinearMap.range_comp,he,H.dualRestrict_ker_eq_dualAnnihilator] at hm
  have hh : finrank ℚ (LinearMap.range f ⊓ H.dualAnnihilator : Submodule ℚ (Dual ℚ E)) ≤
      codim H := (Submodule.finrank_mono inf_le_right).trans_eq
        (Subspace.quotEquivAnnihilator H).finrank_eq.symm
  exact hm.symm.le.trans (Nat.add_le_add_left hh _)

def paired (H : Submodule ℚ E) (B : ι → BilinForm ℚ E) :
    H →ₗ[ℚ] ((i : ι) → LinearMap.range ((B i).domRestrict H)) :=
  LinearMap.pi fun i => ((B i).domRestrict H).rangeRestrict

def radical (H : Submodule ℚ E) (B : ι → BilinForm ℚ E) : Submodule ℚ E :=
  (paired H B).ker.map H.subtype

omit [FiniteDimensional ℚ E] in
theorem radical_le (H : Submodule ℚ E) (B : ι → BilinForm ℚ E) :
    radical H B ≤ H := H.map_subtype_le _

omit [FiniteDimensional ℚ E] in
theorem mem_radical {H : Submodule ℚ E} {B : ι → BilinForm ℚ E} {x : E} :
    x ∈ radical H B ↔ x ∈ H ∧ ∀ i y, B i x y = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v.property,fun i y => ?_⟩
    have he := congrFun (LinearMap.mem_ker.mp hv) i
    have he' : B i v.val = 0 := congrArg Subtype.val he
    exact DFunLike.congr_fun he' y
  · rintro ⟨hx,h⟩
    refine ⟨⟨x,hx⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext i
    apply Subtype.ext
    exact LinearMap.ext (fun y => h i y)

theorem codim_radical_eq (H : Submodule ℚ E) (B : ι → BilinForm ℚ E) :
    codim (radical H B) = codim H + finrank ℚ (LinearMap.range (paired H B)) := by
  have hu := codim_add (radical H B)
  have he := codim_add H
  have h := (paired H B).finrank_range_add_finrank_ker
  rw [show finrank ℚ (radical H B) = finrank ℚ (paired H B).ker from
    Submodule.finrank_map_subtype_eq _ _] at hu
  omega

variable [Fintype ι]

theorem codim_radical (H : Submodule ℚ E) (B : ι → BilinForm ℚ E) :
    codim (radical H B) ≤ codim H + (∑ i, rankOn H (B i)) + codim H * Fintype.card ι := by
  rw [codim_radical_eq,add_assoc]
  apply Nat.add_le_add_left
  apply (paired H B).range.finrank_le.trans
  rw [Module.finrank_pi_fintype]
  apply (sum_le_sum (s := univ) (fun i _ => full_row_bound H (B i))).trans_eq
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_comm]

theorem central_directions (H : Submodule ℚ E) (B : ι → BilinForm ℚ E)
    (hr : codim H ≤ r) (hN : ∑ i, rankOn H (B i) ≤ N) :
    ∃ T : Submodule ℚ E, T ≤ H ∧ codim T ≤ r+N+r*Fintype.card ι ∧
      ∀ x ∈ T, ∀ i y, B i x y = 0 :=
  ⟨radical H B,radical_le _ _,(codim_radical _ _).trans
    (Nat.add_le_add (Nat.add_le_add hr hN) (Nat.mul_le_mul_right _ hr)),
    fun _ hx => (mem_radical.mp hx).2⟩

omit [Fintype ι] in
theorem final_centre {H K : Submodule ℚ E} {B : ι → BilinForm ℚ E}
    (hK : K ≤ radical H B) (F : BilinForm ℚ E)
    (hk : codim K ≤ k) (hF : rankOn K F ≤ N) :
    ∃ T : Submodule ℚ E, T ≤ K ∧ codim T ≤ 2*k+N ∧
      ∀ x ∈ T, (∀ i y, B i x y = 0) ∧ ∀ y, F x y = 0 := by
  obtain ⟨T,ht,hd,hv⟩ := central_directions K (fun _ : Fin 1 => F) hk
    (show ∑ _ : Fin 1, rankOn K F ≤ N by simpa using hF)
  rw [Fintype.card_fin] at hd
  exact ⟨T,ht,by omega,fun x hx => ⟨(mem_radical.mp (hK (ht hx))).2,hv x hx 0⟩⟩

#print axioms full_row_bound
#print axioms codim_radical
#print axioms central_directions
#print axioms final_centre

end Cyclic.Sharp.Nil
end
