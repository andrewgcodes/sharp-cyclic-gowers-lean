import OrdersSparse

/-! One subset for every labelling satisfying the prescribed relations.
The choice is made in the free rational vector space modulo the given
rows and therefore also works modulo target-specific error spaces. -/
noncomputable section
namespace Cyclic.Orders
open Sharp Module
open scoped Classical
set_option autoImplicit false

variable {H V W : Type} [AddCommGroup H] [Fintype H]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {r k : ℕ}

omit [AddCommGroup H] [Fintype H] in
lemma On.map {q : H → V} {S : H → Prop} (h : On q S r) (L : V →ₗ[ℚ] W) :
    On (L ∘ q) S r := by
  obtain ⟨U,hu,hd,he⟩ := h
  exact ⟨U.map L,inferInstance,(Submodule.finrank_map_le _ _).trans hd,fun x hx =>
    ⟨q x,he x hx,rfl⟩⟩

omit [AddCommGroup H] in
lemma On.lift {q : H → V} {S : H → Prop} {D : Submodule ℚ V} [Module.Finite ℚ D]
    (h : On (D.mkQ ∘ q) S r) : On q S (r + finrank ℚ D) := by
  obtain ⟨B,hb,hd,hx⟩ := h
  let U := Submodule.span ℚ (q '' {x | S x})
  let hfin : Module.Finite ℚ U := Module.Finite.span_of_finite _ (Set.toFinite _)
  let L := D.mkQ.comp U.subtype
  have hL : L.range ≤ B := by
    rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx',rfl⟩
    exact hx x hx'
  have hk : L.ker.map U.subtype ≤ D := by
    rintro _ ⟨x,hw,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero D).mp hw
  have he := L.finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq U L.ker] at he
  exact ⟨U,hfin,he.ge.trans (Nat.add_le_add ((Submodule.finrank_mono hL).trans hd)
    (Submodule.finrank_mono hk)),fun x h' => Submodule.subset_span ⟨x,h',rfl⟩⟩

omit [Module ℚ V] [Module ℚ W] in
lemma alt_map (q : Word k → V) (L : V →+ W) :
    alt (L ∘ q) = L (alt q) := by simp only [alt,Function.comp_apply,map_sum,map_zsmul]

def relations (E : Params k H → Prop) : Submodule ℚ (H → ℚ) :=
  Submodule.span ℚ ((fun x : Params k H =>
    alt (fun w => Pi.single (slot w x) (1:ℚ))) '' {x | E x})

def universal (E : Params k H → Prop) (x : H) :=
  (relations E).mkQ (Pi.single x (1:ℚ))

omit [Fintype H] in
lemma universal_exact {E : Params k H → Prop} {x : Params k H} (hx : E x) :
    alt (fun w => universal E (slot w x)) = 0 := by
  simp only [universal,alt,← map_zsmul,← map_sum]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x,hx,rfl⟩)

lemma universal_factor {E : Params k H → Prop} (q : H → V)
    (he : ∀ x, E x → alt (fun w => q (slot w x)) = 0) :
    ∃ L : ((H → ℚ) ⧸ relations E) →ₗ[ℚ] V, L ∘ universal E = q := by
  let l := Fintype.linearCombination ℚ q
  have hl (x : H) : l (Pi.single x (1:ℚ)) = q x := by
    simp [l,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have hm : relations E ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa only [alt,map_sum,map_zsmul,hl] using he x hx
  exact ⟨(relations E).liftQ l hm,funext hl⟩

theorem simultaneous (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (A : H → Prop) (E : Params k H → Prop), (∀ x, E x → inside A x) →
      eps n ≤ Cube.pr E →
      ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : H → V)
          (D : Submodule ℚ V) [Module.Finite ℚ D],
          (∀ x, E x → alt (fun w => q (slot w x)) ∈ D) →
          On q S (C*n^C + finrank ℚ D) := by
  obtain ⟨C,hc,h⟩ := sparse k
  refine ⟨C,hc,?_⟩
  intro n hn H _ _ A E hi hd
  have he : eps n ≤ Cube.pr (exactCube (d:=k) A (universal E)) :=
    hd.trans (Cube.pr_mono fun x hx => ⟨hi x hx,universal_exact hx⟩)
  obtain ⟨S,hs,ht,hw⟩ := h hn A (universal E) he
  refine ⟨S,hs,ht,?_⟩
  intro V _ _ q D _ hD
  obtain ⟨L,hL⟩ := universal_factor (E := E) (D.mkQ ∘ q) (by
    intro x hx
    simp only [Function.comp_apply,alt,← map_zsmul,← map_sum]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hD x hx))
  apply On.lift
  rw [← hL]
  exact hw.map L

#print axioms simultaneous
end Cyclic.Orders
end
