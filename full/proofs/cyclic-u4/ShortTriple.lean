import ShortForms

/-! Three simultaneous observations. Use one section of the stacked
system and mask its input in each of the three blocks. Both the three
terms and their common remainder have bounded columns. -/

noncomputable section
open Matrix
open scoped Classical
namespace Cyclic.Short
open Network Records
set_option autoImplicit false

variable {ι κ : Type} {d M n : ℕ} {A B C : Forms (Fin d → ℚ)}

theorem rowSpace_sum (a : ι → Vec d) (b : κ → Vec d) :
    rowSpace (Sum.elim a b) = rowSpace a ⊔ rowSpace b := by
  unfold rowSpace
  rw [← Submodule.span_union]
  apply congrArg (Submodule.span ℚ)
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr j,rfl⟩

theorem Pivot.lift_small {v : ι → Vec d} (p : Pivot v M) (b : ι → ℤ)
    (hb : ∀ i, (b i).natAbs ≤ M) :
    SmallVec (bound d M) (p.lift (fun i => (b i : ℚ))) := by
  refine ⟨p.D,p.num b,p.D_pos,p.D_le.trans height_le_bound,p.num_le b hb,?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, p.lift_num, mul_div_cancel₀ _ p.D_ne]
  rfl

theorem Pivot.lift_cols {v : ι → Vec d} (p : Pivot v M) (a : ι → Vec d)
    (ha : ∀ i, Small M (a i)) (j : Fin d) :
    SmallVec (bound d M) ((p.lift.comp (rationalMatrix a).mulVecLin) (Pi.single j 1)) := by
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  exact p.lift_small (fun i => a i j) (fun i => ha i j)

theorem three_projection (hn : 2 ≤ n) (hd : d ≤ n)
    (ha : ShortForms (2^n) A) (hb : ShortForms (2^n) B) (hc : ShortForms (2^n) C) :
    ∃ R₁ R₂ R₃ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ),
      (∀ z ∈ A.dualCoannihilator, R₁ z = 0) ∧
      (∀ z ∈ B.dualCoannihilator, R₂ z = 0) ∧
      (∀ z ∈ C.dualCoannihilator, R₃ z = 0) ∧
      (∀ z, z - R₁ z - R₂ z - R₃ z ∈ (A ⊔ B ⊔ C).dualCoannihilator) ∧
      (∀ i, SmallVec (2^(n^5)) (R₁ (Pi.single i 1))) ∧
      (∀ i, SmallVec (2^(n^5)) (R₂ (Pi.single i 1))) ∧
      (∀ i, SmallVec (2^(n^5)) (R₃ (Pi.single i 1))) ∧
      (∀ i, SmallVec (2^(n^5)) (((LinearMap.id : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ)) - R₁ - R₂ - R₃) (Pi.single i 1))) := by
  obtain ⟨r,_,a,ha,ha'⟩ := ha
  obtain ⟨s,_,b,hb,hb'⟩ := hb
  obtain ⟨t,_,c,hc,hc'⟩ := hc
  change A = rowSpace a at ha'
  change B = rowSpace b at hb'
  change C = rowSpace c at hc'
  let I := (Fin r ⊕ Fin s) ⊕ Fin t
  let v : I → Vec d := Sum.elim (Sum.elim a b) c
  let v₁ : I → Vec d := Sum.elim (Sum.elim a 0) 0
  let v₂ : I → Vec d := Sum.elim (Sum.elim 0 b) 0
  let v₃ : I → Vec d := Sum.elim 0 c
  have hv : ∀ i, Small (2^n) (v i) := by
    rintro ((i|j)|l)
    · exact ha i
    · exact hb j
    · exact hc l
  obtain ⟨p⟩ := exists_pivot v hv
  let R := fun w : I → Vec d => p.lift.comp (rationalMatrix w).mulVecLin
  have hsum : rowSpace v = A ⊔ B ⊔ C := by
    rw [ha',hb',hc',← rowSpace_sum,← rowSpace_sum]
  have hs : LinearMap.id - R v₁ - R v₂ - R v₃ = p.kerProject := by
    apply LinearMap.ext
    intro x
    have he : (rationalMatrix v).mulVecLin x = (rationalMatrix v₁).mulVecLin x +
        (rationalMatrix v₂).mulVecLin x + (rationalMatrix v₃).mulVecLin x := by
      funext i
      rcases i with ((i|i)|i) <;>
        simp [rationalMatrix, v,v₁,v₂,v₃, Matrix.mulVec_apply, dotProduct]
    simp only [R, Pivot.kerProject, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, he,map_add]
    abel
  have hz : Small (2^n) (0 : Vec d) := fun j => by simp
  have hbound := bound_le hn hd (le_refl (2^n))
  refine ⟨R v₁,R v₂,R v₃,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ha',rowSpace_perp]
    intro z hz
    have hzero : (rationalMatrix v₁).mulVecLin z = 0 := by
      funext i
      rcases i with ((i|i)|i)
      · exact congrFun (LinearMap.mem_ker.mp hz) i
      · simp [v₁,rationalMatrix,Matrix.mulVec_apply,dotProduct]
      · simp [v₁,rationalMatrix,Matrix.mulVec_apply,dotProduct]
    change p.lift ((rationalMatrix v₁).mulVecLin z) = 0
    rw [hzero,map_zero]
  · rw [hb',rowSpace_perp]
    intro z hz
    have hzero : (rationalMatrix v₂).mulVecLin z = 0 := by
      funext i
      rcases i with ((i|i)|i)
      · simp [v₂,rationalMatrix,Matrix.mulVec_apply,dotProduct]
      · exact congrFun (LinearMap.mem_ker.mp hz) i
      · simp [v₂,rationalMatrix,Matrix.mulVec_apply,dotProduct]
    change p.lift ((rationalMatrix v₂).mulVecLin z) = 0
    rw [hzero,map_zero]
  · rw [hc',rowSpace_perp]
    intro z hz
    have hzero : (rationalMatrix v₃).mulVecLin z = 0 := by
      funext i
      rcases i with (i|i)
      · simp [v₃,rationalMatrix,Matrix.mulVec_apply,dotProduct]
      · exact congrFun (LinearMap.mem_ker.mp hz) i
    change p.lift ((rationalMatrix v₃).mulVecLin z) = 0
    rw [hzero,map_zero]
  · intro z
    rw [← hsum,rowSpace_perp]
    have h := p.kerProject_mem z
    rw [← hs] at h
    exact h
  · intro i
    refine (p.lift_cols _ ?_ i).mono hbound
    rintro ((j|j)|j)
    · exact ha j
    · exact hz
    · exact hz
  · intro i
    refine (p.lift_cols _ ?_ i).mono hbound
    rintro ((j|j)|j)
    · exact hz
    · exact hb j
    · exact hz
  · intro i
    refine (p.lift_cols _ ?_ i).mono hbound
    rintro (j|j)
    · exact hz
    · exact hc j
  · rw [hs]
    exact fun i => (p.kerProject_small i).mono hbound

#print axioms three_projection

end Cyclic.Short
end
