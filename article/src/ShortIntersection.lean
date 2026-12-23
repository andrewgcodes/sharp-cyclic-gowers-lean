import ShortControl

/-! §7.5. Bounded-height intersections and short decompositions in
sums of annihilators. All rows are chosen in the input space. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Cyclic.Short
open Network Records
set_option autoImplicit false

variable {ι κ : Type} {d n M r : ℕ} {A B : Forms (Fin d → ℚ)}

theorem perp_inf (A B : Forms (Fin d → ℚ)) :
    (A ⊓ B).dualCoannihilator = A.dualCoannihilator ⊔ B.dualCoannihilator := by
  have h : (A.dualCoannihilator ⊔ B.dualCoannihilator).dualAnnihilator = A ⊓ B := by
    rw [Submodule.dualAnnihilator_sup_eq, Subspace.dualCoannihilator_dualAnnihilator_eq,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [← h, Subspace.dualAnnihilator_dualCoannihilator_eq]

theorem ShortForms.perp (ha : ShortForms (2^n) A) (hn : 2 ≤ n) (hd : d ≤ n) :
    ∃ r ≤ d, ∃ v : Fin r → Vec d, (∀ i, Small (2^(n^5)) (v i)) ∧
      A.dualCoannihilator = Submodule.span ℚ (Set.range (fun i => rat (v i))) := by
  obtain ⟨k,_,v,hv,he⟩ := ha
  obtain ⟨p⟩ := exists_pivot v hv
  change A = rowSpace v at he
  rw [he, rowSpace_perp]
  exact ⟨d-p.k,Nat.sub_le _ _,p.kernelRow,fun i j =>
    (p.kernelRow_le i j).trans (bound_le hn hd le_rfl),p.kernel_span.symm⟩

theorem span_sum (v : ι → Vec d) (w : κ → Vec d) :
    Submodule.span ℚ (Set.range (fun i => rat (Sum.elim v w i))) =
      Submodule.span ℚ (Set.range (fun i => rat (v i))) ⊔
      Submodule.span ℚ (Set.range (fun i => rat (w i))) := by
  have he : (fun i => rat (Sum.elim v w i)) =
      Sum.elim (fun i => rat (v i)) (fun i => rat (w i)) := by
    funext i
    cases i <;> rfl
  rw [he,Set.Sum.elim_range, Submodule.span_union]

theorem ShortForms.inf (ha : ShortForms (2^n) A) (hb : ShortForms (2^n) B)
    (hn : 2 ≤ n) (hd : d ≤ n) : ShortForms (2^(n^25)) (A ⊓ B) := by
  obtain ⟨_,_,v,hv,he⟩ := ha.perp hn hd
  obtain ⟨_,_,w,hw,hf⟩ := hb.perp hn hd
  have h5 : n ≤ n^5 := Nat.le_self_pow (by decide) _
  have h : ∀ i, Small (2^(n^5)) (Sum.elim v w i) := by
    rintro (i|i)
    · exact hv i
    · exact hw i
  have h₀ := short_annihilator (hn.trans h5) (hd.trans h5) _ h
  rw [span_sum, ← he, ← hf, ← perp_inf, Subspace.dualCoannihilator_dualAnnihilator_eq,
    ← pow_mul] at h₀
  exact h₀

/-- Bound tailored to the two groups of terms used after taking a
basis of their union. With m ≥ 3 the factor r is absorbed by m² bits. -/
theorem smallVec_sum_quadratic (hm : 3 ≤ M) (hr : r ≤ M) {c : Fin r → ℚ}
    (hc : SmallVec (2^M) c) (v : Fin r → Vec d) (hv : ∀ i, Small (2^M) (v i)) :
    SmallVec (2^(M^2)) (∑ i, c i • rat (v i)) := by
  obtain ⟨q,z,hq,hq',hz,he⟩ := hc
  refine ⟨q,fun j => ∑ i, z i * v i j,hq,hq'.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)),?_,?_⟩
  · intro j
    refine (sum_bound _ (B := 2^M*2^M) ?_).trans ?_
    · intro i
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hz _) (hv _ _)
    · refine (Nat.mul_le_mul_right _ (hr.trans Nat.lt_two_pow_self.le)).trans ?_
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · funext j
    rw [Finset.smul_sum, Finset.sum_apply]
    simp only [rat, Int.cast_sum, Int.cast_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t : ℚ => t * (v i j : ℚ)) (congrFun he i)

theorem split_annihilator (hn : 2 ≤ n) (hd : d ≤ n) (ha : ShortForms (2^n) A)
    (hb : ShortForms (2^n) B) (x : Fin d → ℚ) (hx : x ∈ (A ⊓ B).dualCoannihilator)
    (hs : SmallVec (2^n) x) :
    ∃ u v, u ∈ A.dualCoannihilator ∧ v ∈ B.dualCoannihilator ∧ u + v = x ∧
      SmallVec (2^(n^60)) u ∧ SmallVec (2^(n^60)) v := by
  obtain ⟨a,_,f,hf,ea⟩ := ha.perp hn hd
  obtain ⟨b,_,g,hg,eb⟩ := hb.perp hn hd
  let w := Sum.elim f g
  let w₁ : Fin a ⊕ Fin b → Vec d := Sum.elim f 0
  let w₂ : Fin a ⊕ Fin b → Vec d := Sum.elim 0 g
  have hz : rat (0 : Vec d) = 0 := by ext; simp [rat]
  have h5 : n ≤ n^5 := Nat.le_self_pow (by decide) _
  have h30 : n^5 ≤ n^30 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : 3 ≤ n^30 := (show 3 ≤ n^2 from (by nlinarith)).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hw (i) : SmallVec (2^(n^5)) (rat (w i)) := by
    apply smallVec_rat (by positivity)
    cases i with
    | inl i => exact hf i
    | inr i => exact hg i
  rw [perp_inf, ea, eb, ← span_sum] at hx
  obtain ⟨k,hk,r,_,_,h⟩ := short_basis_bits _ (hn.trans h5) (hd.trans h5) hw
  obtain ⟨c,hc,he⟩ := h x hx (hs.bits_mono h5)
  rw [← pow_mul] at hc
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) h30
  have hk' := hk.trans (hd.trans (h5.trans h30))
  refine ⟨∑ i, c i • rat (w₁ (r i)),∑ i, c i • rat (w₂ (r i)),?_,?_,?_,?_,?_⟩
  · rw [ea]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    cases r i with
    | inl j => exact Submodule.subset_span (Set.mem_range_self j)
    | inr j => simp [w₁,hz]
  · rw [eb]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    cases r i with
    | inl j => simp [w₂,hz]
    | inr j => exact Submodule.subset_span (Set.mem_range_self j)
  · rw [← he, ← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_add]
    cases r i <;> simp [w₁,w₂,w,hz]
  · rw [show n^60 = (n^30)^2 by ring]
    apply smallVec_sum_quadratic h3 hk' hc (w₁ ∘ r)
    intro i j
    rw [Function.comp_apply]
    cases r i with
    | inl l => exact (hf l j).trans hl
    | inr l => simp [w₁]
  · rw [show n^60 = (n^30)^2 by ring]
    apply smallVec_sum_quadratic h3 hk' hc (w₂ ∘ r)
    intro i j
    rw [Function.comp_apply]
    cases r i with
    | inl l => simp [w₂]
    | inr l => exact (hg l j).trans hl

#print axioms ShortForms.perp
#print axioms ShortForms.inf
#print axioms split_annihilator

end Cyclic.Short
end
