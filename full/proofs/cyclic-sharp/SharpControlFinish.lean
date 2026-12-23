import SharpControlProjected
import SharpNetworkProjectedEnergy
import SharpDenomPrimitiveCut

/-! A rank bound on the retained Fourier modes adds directly to the
codimension of the current flat. No dimension factor enters the pairing. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet.Flat
open Coord MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false
variable {d N s r n D R : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) r}
  (h : p.Flat i)
include h

lemma descend (j : Primitive r s) : p.Flat (i.comp j) :=
  ⟨(i.comp_K_le j).trans h.passive,fun x hx => h.middle x (i.comp_K_le j hx),
    fun x hx => h.top x (i.comp_K_le j hx)⟩

theorem rank_test (hf : ∀ x, ‖f x‖ ≤ 1) (hd : Nil.codim i.K ≤ D)
    (W : Finset (Z r)) (hr : rank W ≤ R)
    (he : eps n ≤ ∑ k ∈ W, (∫ x, Last.power (p.track i) x k ∂Ext.μ (M G χ))) :
    ∃ Ψ : Regular.Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧
      (Regular.observe G Ψ).Cover (8*(N+1)^2 + 3*(D+R)) ∧
      eps (n+5) ≤ ‖Regular.pointPair G f Ψ‖ := by
  let u := Split.choose (Split.freq W)
  let j := Primitive.ofSplit u
  have hW (k : Z r) (hk : k ∈ W) (t) : mFourier k (j.torus t) = 1 := by
    rw [show j = _ from rfl,Primitive.ofSplit_torus]
    exact u.kills hk t
  have hcod : Nil.codim (i.comp j).K ≤ D+R := by
    rw [i.comp_codim,show Nil.codim j.K = rank W from Primitive.split_codim u]
    exact Nat.add_le_add hd hr
  exact (h.descend j).projected_eps hf hcod (he.trans (h.projected_lower hf W j hW))

#print axioms descend
#print axioms rank_test
end Cyclic.Sharp.Vertical.Packet.Flat
