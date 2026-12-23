import OrdersShortNearFourSystem

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}

variable {r : ℕ}

namespace Pivot
variable (p : Pivot Λ)

/-- Return to the original group, retaining the coordinates of the
projection and measuring the residual along the primitive vector. -/
theorem extend (s : System p.image r) : Nonempty (System Λ (r+1)) := by
  choose b hb he hn using fun i => p.lift (s.mem i)
  let c : Fin r → E →ₗ[ℝ] ℝ := fun i => (s.c i).comp p.proj
  let u : E →ₗ[ℝ] E := LinearMap.id - ∑ i, (c i).smulRight (b i)
  have hu (x : E) : u x = x - ∑ i, c i x • b i := by
    simp [u,LinearMap.sum_apply]
  have hp (x : E) (hx : x ∈ Λ) : p.proj (u x) = 0 := by
    have hi := s.reconstruct (p.proj x) ((p.mem_image _).mpr ⟨x,hx,rfl⟩)
    rw [hu,map_sub,map_sum]
    simpa only [map_smul,he,c,LinearMap.comp_apply] using
      (show p.proj x - (∑ i, s.c i (p.proj x) • s.b i) = 0 from sub_eq_zero.mpr hi)
  have hi (x : E) (hx : x ∈ Λ) (i : Fin r) : ∃ m : ℤ, c i x = (m:ℝ) :=
    s.integer (p.proj x) ((p.mem_image _).mpr ⟨x,hx,rfl⟩) i
  have hm (x : E) (hx : x ∈ Λ) : u x ∈ Λ := by
    rw [hu]
    refine Λ.sub_mem hx (Λ.sum_mem fun i _ => ?_)
    obtain ⟨m,hm⟩ := hi x hx i
    rw [hm,Int.cast_smul_eq_zsmul]
    exact Λ.smul_mem _ (hb i)
  have hc (i j : Fin r) : c i (b j) = if i = j then 1 else 0 := by
    simp only [c,LinearMap.comp_apply,he,s.coeff]
  have hv (i : Fin r) : c i p.v = 0 := by simp [c]
  have hv' : u p.v = p.v := by simp [hu,hv]
  have hb' (j : Fin r) : u (b j) = 0 := by simp [hu,hc,ite_smul]
  refine ⟨Fin.cons p.v b,Fin.cons (p.φ.comp u) c,?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact p.mem
    | succ j => simpa using hb j
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hv,hv',hb',p.unit,hc,Ne.symm (Fin.succ_ne_zero _)]
  · intro x hx i
    cases i using Fin.cases with
    | zero => exact p.kernel (hm x hx) (hp x hx)
    | succ j => simpa using hi x hx j
  · intro x hx
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,LinearMap.comp_apply]
    have h := hp x hx
    rw [p.proj_eq,sub_eq_zero] at h
    rw [← h,hu,sub_add_cancel]
  · intro x
    let A := ∑ i, |c i x| * ‖b i‖
    let B := ∑ i, |s.c i (p.proj x)| * ‖s.b i‖
    have hAB : A ≤ 2*B := by
      unfold B
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hn i) (abs_nonneg _)
    have hA : ‖u x‖ ≤ ‖x‖ + A := by
      rw [hu]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      simpa only [norm_smul,Real.norm_eq_abs] using
        (norm_sum_le univ (fun i => c i x • b i))
    have hB : ‖p.proj x‖ + B ≤ (8:ℝ)^r * ‖p.proj x‖ := s.mass _
    have hp' := mul_le_mul_of_nonneg_left (p.proj_bound x)
      (show 0 ≤ (8:ℝ)^r-1 from sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    rw [Fin.sum_univ_succ,pow_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,LinearMap.comp_apply]
    change ‖x‖ + (|p.φ (u x)| * ‖p.v‖ + A) ≤ _
    linarith only [hAB,hB,hA,hp',p.bound (u x),norm_nonneg x]

end Pivot

theorem build [FiniteDimensional ℝ E] (h : LocallyFinite Λ) :
    ∃ r : ℕ, Nonempty (System Λ r) := by
  induction hn : finrank ℝ (hull Λ) using Nat.strong_induction_on generalizing Λ with
  | h n ih =>
    by_cases hb : ∃ x ∈ Λ, x ≠ 0
    · obtain ⟨p⟩ := pivot h hb
      obtain ⟨r,s⟩ := ih _ ((Submodule.finrank_lt_finrank_of_lt p.descent).trans_eq hn)
        (p.finite h) rfl
      exact ⟨r+1,p.extend s.some⟩
    push Not at hb
    exact ⟨0,⟨0,0,fun i => i.elim0,fun i => i.elim0,fun _ _ i => i.elim0,
      fun x hx => by simp [hb x hx],fun x => by simp⟩⟩

end Reduction

theorem reduced : Reduced := by
  intro E hE hi hf r Λ h hr
  obtain ⟨m,⟨s⟩⟩ := Reduction.build (Λ := Λ) h
  have he : m = r := s.rank.symm.trans hr
  subst m
  exact ⟨s.b,LinearMap.pi s.c,s.mem,s.integer,s.synth,s.norm_pos,s.coord,s.coeff⟩

#print axioms reduced

end Cyclic.Orders.NearFour
end
