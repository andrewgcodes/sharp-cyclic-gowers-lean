import ShortBox

/-! Short bases in the dual coordinate space. We use Records.Forms and
Records.rangeSize directly, so the rational intersection theorem applies. -/

noncomputable section
open Finset Module Matrix
open scoped Classical
namespace Cyclic.Short
open Network Records
set_option autoImplicit false

variable {ι : Type} {d n M N : ℕ} {K L : ℝ}
variable {S : Finset (Fin d → ℚ)} {A B : Forms (Fin d → ℚ)}

def rowForm (a : Vec d) : Dual ℚ (Fin d → ℚ) := Fintype.linearCombination ℚ (rat a)

def rowSpace (v : ι → Vec d) : Forms (Fin d → ℚ) :=
  Submodule.span ℚ (Set.range fun i => rowForm (v i))

def ShortForms (M : ℕ) (A : Forms (Fin d → ℚ)) : Prop :=
  ∃ r ≤ d, ∃ C : Fin r → Vec d, (∀ i, Small M (C i)) ∧
    A = Submodule.span ℚ (Set.range (fun i => rowForm (C i)))

def Inexpensive (M : ℕ) (K : ℝ) (S : Finset (Fin d → ℚ)) (A : Forms (Fin d → ℚ)) : Prop :=
  ShortForms M A ∧ rangeSize S A ≤ K

theorem rowForm_apply (a : Vec d) (x : Fin d → ℚ) :
    rowForm a x = ∑ j, (a j : ℚ) * x j := by
  simp only [rowForm, Fintype.linearCombination_apply, rat, smul_eq_mul, mul_comm (x _)]

theorem rowSpace_perp (v : ι → Vec d) :
    (rowSpace v).dualCoannihilator = (rationalMatrix v).mulVecLin.ker := by
  ext x
  rw [← SetLike.mem_coe, rowSpace, Submodule.coe_dualCoannihilator_span,
    LinearMap.mem_ker, funext_iff]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, rowForm_apply]
  rfl

theorem rowSpace_eq (v : ι → Vec d) :
    rowSpace v = (rationalMatrix v).mulVecLin.ker.dualAnnihilator := by
  rw [← rowSpace_perp, Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem ShortForms.of_rows (v : ι → Vec d) (hv : ∀ i, Small M (v i)) :
    ShortForms M (rowSpace v) := by
  let f := fun i => rowForm (v i)
  obtain ⟨κ,r,_,hs,hl⟩ := exists_linearIndependent' ℚ f
  let := hl.finite
  let := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  have hk : Fintype.card κ ≤ d := by
    simpa only [Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]
      using hl.fintype_card_le_finrank
  refine ⟨_,hk,v ∘ r ∘ e, fun _ => hv _,?_⟩
  change Submodule.span ℚ (Set.range f) = Submodule.span ℚ (Set.range ((f ∘ r) ∘ e))
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, hs]

theorem ShortForms.mono (ha : ShortForms M A) (h : M ≤ N) : ShortForms N A := by
  obtain ⟨r,hr,v,hv,he⟩ := ha
  exact ⟨r,hr,v,fun i j => (hv i j).trans h,he⟩

theorem ShortForms.le (ha : ShortForms M A)
    (h : ∀ a : Vec d, Small M a → rowForm a ∈ A → rowForm a ∈ B) : A ≤ B := by
  obtain ⟨r,_,v,hv,rfl⟩ := ha
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h (v i) (hv i) (Submodule.subset_span (Set.mem_range_self i))

theorem ShortForms.of_le
    (h : ∀ B : Forms (Fin d → ℚ), (∀ a : Vec d, Small M a → rowForm a ∈ A → rowForm a ∈ B) →
      A ≤ B) : ShortForms M A := by
  let I := {a : Vec d // Small M a ∧ rowForm a ∈ A}
  let v : I → Vec d := Subtype.val
  have he : A = rowSpace v := by
    apply le_antisymm
    · apply h
      intro a ha hm
      exact Submodule.subset_span (Set.mem_range_self (⟨a,ha,hm⟩ : I))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact i.property.2
  rw [he]
  exact ShortForms.of_rows v (fun i => i.property.1)

theorem ShortForms.bot : ShortForms M (⊥ : Forms (Fin d → ℚ)) :=
  ShortForms.of_le fun _ _ => bot_le

theorem ShortForms.sup (ha : ShortForms M A) (hb : ShortForms M B) : ShortForms M (A ⊔ B) := by
  apply ShortForms.of_le
  intro U h
  exact sup_le (ha.le fun a he hu => h a he ((le_sup_left : A ≤ A ⊔ B) hu))
    (hb.le fun a he hu => h a he ((le_sup_right : B ≤ A ⊔ B) hu))

theorem ShortForms.iSup {P : ι → Forms (Fin d → ℚ)} (h : ∀ i, ShortForms M (P i)) :
    ShortForms M (⨆ i, P i) := by
  apply ShortForms.of_le
  intro U hu
  exact iSup_le fun i => (h i).le fun a ha hi => hu a ha (le_iSup P i hi)

theorem rangeSize_mono (S : Finset (Fin d → ℚ)) (h : A ≤ B) : rangeSize S A ≤ rangeSize S B := by
  apply Nat.cast_le.mpr
  apply levels_le
  intro x y he
  exact (form_equality S A).mpr fun f hf => (form_equality S B).mp he f (h hf)

theorem rangeSize_sup (S : Finset (Fin d → ℚ)) (A B : Forms (Fin d → ℚ)) :
    rangeSize S (A ⊔ B) ≤ rangeSize S A * rangeSize S B := by
  let g := fun x : S => (evaluation S A x, evaluation S B x)
  have h : levels (evaluation S (A ⊔ B)) ≤ levels g := by
    apply levels_le
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hA : A ≤ equalizer x.val y.val := fun f hf => (form_equality S A).mp h₁ f hf
    have hB : B ≤ equalizer x.val y.val := fun f hf => (form_equality S B).mp h₂ f hf
    exact (form_equality S _).mpr fun _ hf => sup_le hA hB hf
  let : DecidableEq ((Dual ℚ (Fin d → ℚ) → ℚ) × (Dual ℚ (Fin d → ℚ) → ℚ)) := fun a b => Classical.propDecidable (a = b)
  have hs : univ.image g ⊆ (univ.image (evaluation S A)) ×ˢ (univ.image (evaluation S B)) := by
    apply image_subset_iff.mpr
    intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  unfold rangeSize
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  apply h.trans
  simpa [levels] using card_le_card hs

theorem Inexpensive.bot (h : 1 ≤ K) : Inexpensive M K S ⊥ := by
  refine ⟨ShortForms.bot,le_trans ?_ h⟩
  unfold rangeSize levels
  rw [Nat.cast_le_one]
  apply card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  apply (form_equality S _).mpr
  intro f hf
  rw [show f = 0 from hf]
  rfl

theorem Inexpensive.sup (ha : Inexpensive M K S A) (hb : Inexpensive M L S B) :
    Inexpensive M (K*L) S (A ⊔ B) :=
  ⟨ha.1.sup hb.1, (rangeSize_sup S A B).trans (mul_le_mul ha.2 hb.2 (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans ha.2))⟩

theorem Inexpensive.mono (ha : Inexpensive M K S A) (h : M ≤ N) (hl : K ≤ L) :
    Inexpensive N L S A := ⟨ha.1.mono h,ha.2.trans hl⟩

theorem Pivot.kerProject_small {v : ι → Vec d} (p : Pivot v M) (i : Fin d) :
    SmallVec (bound d M) (p.kerProject (Pi.single i 1)) := by
  refine ⟨p.D,p.proj.row i,p.D_pos,p.D_le.trans height_le_bound,p.proj_le i,?_⟩
  rw [p.kerProject_apply, smul_inv_smul₀ p.D_ne, Matrix.mulVec_single_one]
  rfl

theorem projection (hn : 2 ≤ n) (hd : d ≤ n) (ha : ShortForms (2^n) A) :
    ∃ R : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ),
      (∀ x, R x ∈ A.dualCoannihilator) ∧ (∀ x ∈ A.dualCoannihilator, R x = x) ∧
      ∀ i, SmallVec (2^(n^10)) (R (Pi.single i 1)) := by
  obtain ⟨r,_,v,hv,rfl⟩ := ha
  obtain ⟨p⟩ := exists_pivot v hv
  rw [show Submodule.span ℚ (Set.range fun i => rowForm (v i)) = rowSpace v from rfl,
    rowSpace_perp]
  exact ⟨p.kerProject,p.kerProject_mem,p.kerProject_fixed,fun i =>
    ((p.kerProject_small i).mono (bound_le hn hd le_rfl)).bits_mono
      (Nat.pow_le_pow_right (by omega) (by decide))⟩

#print axioms ShortForms.of_rows
#print axioms ShortForms.iSup
#print axioms Inexpensive.sup
#print axioms projection

end Cyclic.Short
end
