import SharpDescentFibreSlots

/-!
# Low-rank extraction from squares on the noncompact extension

All three auxiliary characters are fixed together. The horizontal test
produced by discrete fibre inversion has four unit-bounded factors. Its
extra twist depends on the chosen lifts of the directions and is
independent of the integration variable on the testing torus.
-/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false

variable {d m t n : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}
    {q : TorusPair d → Ext M × Ext M}

lemma factor_term (H : Torus t → Ext M → ℂ) (z : Torus t) (x : Ext M)
    (p : Ext M × Ext M) (u : Aux m) :
    resolved H z p x u =
      twist u p * ((H z x * Ext.char (opposite M u) x) *
        (packet (barred H) z (freq M u.1) (x.base+p.1.base) *
        (packet (barred H) z (freq M u.2.1) (x.base+p.2.base) *
         packet H z (freq M u.2.2) (x.base+(p.1.base+p.2.base))))) := by
  simp only [resolved,probe,twist,opposite,Ext.add_base,Ext.char_neg_left,Ext.char_add_left,
    Ext.char_neg,Ext.char_add,map_mul]
  ring

theorem factor_fibre (H : Torus t → Ext M → ℂ) (z : Torus t) (a : TorusPair d) (x : Torus d)
    (p : Ext M × Ext M) (hp₁ : p.1.base = a 0) (hp₂ : p.2.base = a 1) (u : Aux m) :
    (∑' l, resolved H z p (Ext.mk M x l) u) = twist u p * slotProduct (slots H u) z a x := by
  rw [four_slots]
  simp only [factor_term,Ext.mk_base,hp₁,hp₂,tsum_mul_left,tsum_mul_right]
  rfl

theorem Data.resolves (h : Data H) (hq : Measurable q)
    (h₁ : ∀ a, (q a).1.base = a 0) (h₂ : ∀ a, (q a).2.base = a 1) :
    Resolves (law m) H q (fun u a => twist u (q a)) (slots H) := by
  refine ⟨twist_meas hq,fun u a => (twist_unit u (q a)).le,h.slots_meas,h.slots_unit,?_⟩
  intro z a x
  rw [h.resolve_fibre]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (factor_fibre H z a x (q a) (h₁ a) (h₂ a)))

/-- The constants are exactly those of the mixed compact theorem. -/
theorem statement : Statement := by
  obtain ⟨C,hC,h⟩ := mixed_torus_unconditional
  refine ⟨C,hC,?_⟩
  intro d m t n hn M H q hH hs hb hq h₁ h₂ E γ hE hγ hfin hh
  have hdata : Data H := ⟨hH,hs,hb⟩
  have hr := hdata.resolves hq h₁ h₂
  obtain ⟨u,hu⟩ := hr.select hdata hE hγ hh
  exact h hn E γ (fun a => twist u (q a)) (slots H u) hE hγ hfin
    (hr.amplitude_meas u) (hr.slot_meas u) (hr.amplitude_unit u) (hr.slots_unit u) hu

#print axioms factor_fibre
#print axioms Data.resolves
#print axioms statement

end Cyclic.Sharp.Fibre
