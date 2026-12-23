import ShortIndividualMetric

/-! Convert a signed span on a large subset to short integral
coordinates on the whole group, with a small set of tags. -/

noncomputable section

open Finset
open scoped Classical Pointwise

namespace Cyclic.Short.Individual
open Cube Counting
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n : ℕ} {K : ℝ}

def cols (T : Finset V) (i : Fin T.card) : V := (T.equivFin.symm i).1

def flags (T U : Finset V) (i : Fin T.card) : ℤ := if cols T i ∈ U then 1 else 0

omit [AddCommGroup V] in
theorem flag_le (T U : Finset V) (i : Fin T.card) : (flags T U i).natAbs ≤ 1 := by
  unfold flags
  split <;> decide

theorem flags_eval (T U : Finset V) (h : U ⊆ T) :
    ∑ i, flags T U i • cols T i = Balls.total U := by
  simp only [flags, ite_smul, one_smul, zero_smul]
  change (∑ i, if (T.equivFin.symm i).1 ∈ U then (T.equivFin.symm i).1 else 0) = _
  have hU : T.filter (fun x => x ∈ U) = U := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hx => h hx)
  rw [Equiv.sum_comp T.equivFin.symm (fun v : T => if v.1 ∈ U then v.1 else 0),
    ← Finset.sum_subtype T (fun _ => Iff.rfl) (fun v => if v ∈ U then v else 0),
    ← Finset.sum_filter, hU]
  rfl

theorem signed_span {T : Finset V} {q : ℕ} {v : V} (h : (exactBalls V).spans T q v) :
    ∃ c : Fin T.card → ℤ, (∀ j, (c j).natAbs ≤ 2) ∧ v = ∑ j, c j • cols T j := by
  obtain ⟨U,hU,W,hW,hw⟩ := h
  change v - (Balls.total U - Balls.total W) = 0 at hw
  refine ⟨fun j => flags T U j - flags T W j,?_,?_⟩
  · intro j
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (flag_le _ _ _) (flag_le _ _ _))
  · simp only [sub_smul, Finset.sum_sub_distrib, flags_eval T U hU, flags_eval T W hW]
    exact sub_eq_zero.mp hw

theorem tag_bound (f : H → V) (hk : 2 ≤ K) (hdef : len (defects f) ≤ K)
    (F : Finset H) (hF : len F ≤ K^288308) :
    len (F.image f + (defects f - defects f)) ≤ K^288310 := by
  have hk0 : 0 ≤ K := by linarith
  apply (len_add _ _).trans
  rw [show 288310 = 288308 + 2 by rfl, pow_add, sq]
  exact mul_le_mul ((len_image _ _).trans hF)
    ((len_sub _ _).trans (mul_le_mul hdef hdef (len_nonneg _) hk0))
    (len_nonneg _) (by positivity)

/-- At this stage the coefficients are bounded by four but their
joint additive defect has not yet been controlled. -/
theorem initial (f : H → V) (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (hdef : len (defects f) ≤ K) (him : len (values f) ≤ 2^n) :
    ∃ d ≤ n^208000, ∃ (U : Fin d → V) (z : H → Fin d → ℤ) (t : H → V),
      (∀ x j, (z x j).natAbs ≤ 4) ∧ len (values t) ≤ K^288310 ∧
      ∀ x, f x = (∑ j, z x j • U j) + t x := by
  obtain ⟨S,x₀,T,q,hx₀,hS,hT,hs⟩ := metric_cover f hn hk hkn hdef him
  have hcov : ((univ + S).card : ℝ) ≤ K^288308 * (S.card : ℝ) := (len_card _).trans hS
  obtain ⟨F,_,hF,hcover⟩ := Finset.ruzsa_covering_add (show S.Nonempty from ⟨x₀,hx₀⟩) hcov
  let tags := F.image f + (defects f - defects f)
  have h (x : H) : ∃ (c : Fin T.card → ℤ) (y : V),
      (∀ j, (c j).natAbs ≤ 4) ∧ y ∈ tags ∧ f x = (∑ j, c j • cols T j) + y := by
    obtain ⟨a,ha,w,hw,hw'⟩ := mem_add.mp (hcover (mem_univ x))
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hw
    have he : x + v = a + u := by rw [← hw']; abel
    obtain ⟨c,hc,ec⟩ := signed_span (hs u hu)
    obtain ⟨b,hb,eb⟩ := signed_span (hs v hv)
    refine ⟨fun j => c j - b j, f a + (defect f x v - defect f a u),?_,?_,?_⟩
    · intro j
      exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hc j) (hb j))
    · exact add_mem_add (mem_image_of_mem f ha) (sub_mem_sub (defect_mem _ _ _) (defect_mem _ _ _))
    · simp only [sub_smul, Finset.sum_sub_distrib, ← ec, ← eb, defect, he]
      abel
  choose z t hz ht he using h
  refine ⟨T.card,hT,cols T,z,t,hz,?_,he⟩
  refine (len_mono ?_).trans (tag_bound f hk hdef F hF)
  exact image_subset_iff.mpr fun x _ => ht x

#print axioms signed_span
#print axioms initial

end Cyclic.Short.Individual
end
