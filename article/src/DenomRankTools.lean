import DenomBox
import PartnersRankDefs

/-! Section 8.4. Separate rank from the bit bound at each rescaling
and permit the error columns to be used in all eight descriptions. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Rank
open Counting Cube Exact
open Partners.Rank (Mixed Individual RowCoverRank RowsRank)
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {a b c d e k L n r s C : ℕ} {K : ℝ}


theorem common [Module ℚ V] {A : H → Prop} {f : H → V} {E : Box H → Prop}
    {P : Fin d → V} (hk : 2 ≤ K) (hE : 1/K^a ≤ pr E)
    (h : ∀ u, E u → internal A u ∧ (∀ i, RBox b P (f (vertex i u))) ∧ IBox c P (delta f u))
    (hn : 2 ≤ n) (hd : d ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    Result A f K ((a+1)*11) d (n^33) := by
  let Z := Fintype.linearCombination ℚ P
  have hkn : 2 ≤ K^(a+1) := hk.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K) (show 1 ≤ a+1 by omega))
  have he : size H^4/K^(a+1) ≤ num E := by
    rw [← box_size, ← popular]
    have hp : 0 < K := by linarith
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))).trans hE
  have hbox (u) (hu : E u) (i : Idx) : RationalBox n Z (f (vertex i u)) :=
    rBox_as_map (((h u hu).2.1 i).mono hb)
  have halt (u) (hu : E u) : IntegralBox n Z (delta f u) :=
    iBox_as_map ((h u hu).2.2.mono hc)
  obtain ⟨W,S,hs,hW⟩ := common_label_box_columns E (fun _ => f) Z n hn hd hbox hkn he halt
  rw [← pow_mul] at hs
  refine ⟨d,le_rfl,W,S,hs,?_⟩
  intro x hx
  obtain ⟨⟨t,ht⟩,hz⟩ := hW x hx
  have ha := (h (x,t) ht).1 base
  rw [vertex_base] at ha
  exact ⟨ha,hz⟩

theorem append_right {P : Fin d → V} {W : Fin e → V} {U : Fin k → V} {v : V}
    (h : RBox b (Fin.append P W) v)
    (h' : ∀ z : Fin e → ℤ, (∀ i, (z i).natAbs ≤ 2^b) → IBox b U (ev W z)) :
    RBox b (Fin.append P U) v := by
  obtain ⟨D,z,hD,hd,hz,he⟩ := h
  rw [ev,Fin.sum_univ_add] at he
  simp only [Fin.append_left,Fin.append_right] at he
  let w := fun i => z (Fin.natAdd d i)
  let u := fun i => z (Fin.castAdd e i)
  have he' : D • v = ev P u + ev W w := he
  obtain ⟨z',hz',he''⟩ := h' w (fun _ => hz _)
  exact ⟨D,Fin.append u z',hD,hd,append_bound (fun _ => hz _) hz',by
    rw [ev_append,he',he'']⟩

theorem pad_right {P : Fin d → V} {W : Fin e → V} {v : V} (he : e ≤ r)
    (h : RBox b (Fin.append P W) v) :
    RBox b (Fin.append P (Scalar.padded he W)) v := by
  apply append_right h
  intro z hz
  let f := Fin.castLEEmb he
  let c := Function.extend f z (fun _ => 0)
  have heq (i) : c (f i) = z i := f.injective.extend_apply _ _ _
  have hout (j) (hj : j ∉ Set.range f) : c j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨c,?_,?_⟩
  · intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [heq]
      exact hz i
    · simp [hout j hj]
  · apply Fintype.sum_of_injective f f.injective
    · intro j hj
      rw [hout j hj,zero_smul]
    · intro i
      rw [heq,show Scalar.padded he W (f i) = W i from f.injective.extend_apply _ _ _]

theorem flatten_right {P : Fin d → V} {W : Fin r → Fin e → V} (i : Fin r) {v : V}
    (h : RBox b (Fin.append P (W i)) v) :
    RBox b (Fin.append P (Exact.flatten W)) v :=
  append_right h (fun z hz => IBox.flatten (P := W) i ⟨z,hz,rfl⟩)

theorem left (W : Fin e → V) {P : Fin d → V} {x : V} (h : IBox b P x) :
    IBox b (Fin.append P W) x := by
  simpa only [add_zero] using h.append (IBox.zero W b)

theorem consolidate (loss factor : ℕ) {bits : ℕ → ℕ} (h : Growth bits) :
    ∃ C : ℕ, loss ≤ C ∧ factor ≤ C ∧ ∀ n : ℕ, 2 ≤ n → bits n ≤ n^C := by
  obtain ⟨e,he⟩ := h
  exact ⟨loss+factor+e,by omega,by omega,fun n hn =>
    (he n hn).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

#print axioms common
#print axioms flatten_right
end Cyclic.Denom.Rank
end
