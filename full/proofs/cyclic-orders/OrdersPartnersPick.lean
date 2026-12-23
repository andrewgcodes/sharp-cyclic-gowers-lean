import OrdersPartnersTorusMass
import OrdersDenomTorus

/-! Selection and recovery of partial spectral mass, including the
zero-parameter family. The finite set of candidate frequencies may
depend on the family. The rank bound does not. -/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory
open scoped Classical
set_option autoImplicit false

theorem pick (J : ℕ) (h : MixedFinite J) : Pick J := by
  obtain ⟨C,_,hC⟩ := select_labels J h
  refine ⟨2*C+2,by omega,?_⟩
  intro n t hn X _ _ _ _ m _ _ hm i hi F hF hs
  obtain ⟨E,γ,he,hγ,hfin,hlarge,hsel⟩ := Family.select m i hi hF hn hs
  obtain ⟨W,hW,hcap⟩ := hC (n := 2*n) (by omega) m hm i hi F hF E γ he hγ hfin hlarge hsel
  exact ⟨W,hW.trans (Selection.rank_scale hn),Family.from_labels m i hi hF he hγ hsel W hcap⟩

#print axioms pick

end Cyclic.Orders.Toral
end
