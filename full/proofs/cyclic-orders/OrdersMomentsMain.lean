import OrdersMomentsPower
import OrdersMomentsReadouts
import OrdersMomentsTolerance

/-! Integer cochains, formal split arrays, and the common upper-face
primitive. The finite part of the induction uses the propagated lower
bounds of the preceding stage only for weak-row extraction. All other
outputs, including the primitive, are unconditional in those bounds. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d e n B : ℕ} {H A P : Type} [AddCommGroup H] [Fintype H] [AddCommGroup A]
  [Fintype P] [Nonempty P]

def Joint (e : ℕ) {S : Set (Row d)} (D : Removal e B S)
    (a : Params k H → Multi k → Row d) (w : Params k H → Word k → Row d)
    (f : H → Fin d → ℝ) (c : Params k H) :=
  (∀ α, degree α ≤ e →
    e.factorial • ((D.D : ℤ) • a c α) =
      (∑ t, vertexCoeff e t α • w c t) +
      e.factorial • ∑ i, D.coeff (a c α) i • (D.basis i).1) ∧
  Matches e (w c) f c ∧
  ∀ (y : Params k ℝ) (j : Fin d),
    (e.factorial : ℝ) * evaluate e y (fun α => (D.L (a c α) j : ℝ)) =
      alt (fun t => f (slot t c) j * slot t y ^ e)

theorem integration {V : Params k H → Prop} (label : Params k H → P)
    {a : Params k H → Multi k → Row d} {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ radius k)
    (hv : pr (fun c => ¬V c) ≤ η)
    (ha : ∀ c α, degree α ≤ e → ∀ j, (a c α j).natAbs ≤ B) :
    ∃ (D : Removal e B (Rows e a (retain V label η)))
      (w : Params k H → Word k → Row d) (f : H → Fin d → ℝ),
      (∀ c t j, |(w c t j : ℝ)| ≤ volume k * (e.factorial * (projectBound e d B : ℝ))) ∧
      Primitive k (min e k) (e.factorial * (projectBound e d B : ℝ)) f ∧
      pr (fun c => ¬Joint e D a w f c) ≤ finalCost k * (4*η) := by
  obtain ⟨D,w,f,hw,hf,hg⟩ := retained_recovery label hη hv ha (tolerance hη hsmall).1
  refine ⟨D,w,f,hw,hf,(pr_mono ?_).trans hg⟩
  intro c hc he
  exact hc ⟨D.expand_row he.1,he.2,power_identity he.1 he.2⟩

omit [Fintype H] in
theorem basis_lower {G : Fin k → Params k H → H → Prop} {a : Params k H → Multi k → Row d}
    (D : Removal e B (Rows e a G)) (he : 0 < e)
    (ha : ∀ c α, degree α ≤ e → ∀ j, (a c α j).natAbs ≤ B)
    {U : Fin d → (Fin e → H) → A} (hz : ∀ j, vanishes (U j)) (hs : ∀ j, symm (U j))
    (Q : (Fin e → H) → Budget A)
    (hU : ∀ h j, localDefects (Q h) h (U j))
    (hp : ∀ h, Propagated (Q h) n (polarRow U) a G h) (i : Fin D.rank) (h : Fin e → H) :
    (Q h).holds (rowCost k e d n B) (e.factorial • polarRow U (D.basis i).1 h) :=
  row_polarization he ha hz hs (hU h) (hp h) _ (D.basis i).2

theorem base {g : H → ℝ} {u : Fin d → ℝ} {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ radius k)
    (h : pr (fun c : Params k H => ¬(box u).holds B (diff univ g c)) ≤ η) :
    ∃ (D : ℕ) (v : H → Fin d → ℝ) (a : ℝ), 0 < D ∧ D ≤ Short.height d (rowBound 0 B) ∧
      (∀ x j, |v x j| ≤ volume k * (volume k * (projectBound 0 d B : ℝ))) ∧
      (∀ c : Params k H, ∃ z : Row d, diff univ v c = castRow z) ∧
      pr (fun x => g x ≠ a + (∑ j, v x j * u j) / D) ≤ 2 * loss k η :=
  tag_free hη h (tolerance hη hsmall).2

#print axioms integration
#print axioms basis_lower
#print axioms base
end Cyclic.Orders.Moments
end
