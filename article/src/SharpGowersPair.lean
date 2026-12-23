import SharpGowersPairHaar
import SharpGowersPairFormula

/-! Pair reduction for the pure modes of degree two and three.
The integer shift selects a readout inside one fixed compact family.
All paired cycles use the same lower-degree model. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical MeasureTheory
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d p k : ℕ} {G : Model d}

lemma Pair.evaluate [NeZero p] (hk : k=2 ∨ k=3) (hd : degree G k)
    {l : Z (count G k)} {f : Regular.Readout G} (hf : Pure G k l f)
    (g : Cycle G p) (h x : ZMod p) :
    (Pair.output hk hd hf).curry (g.x h.val)
      ((Pair.model G k).project ((Pair.cycle G k g h.val).rep x)) =
      conj (f (G.project (g.rep x))) * f (G.project (g.rep (x+h))) := by
  change (Pair.output hk hd hf).curry _ ((Pair.model G k).project
    (Pair.encode G k (g.path x.val) ((g.shift h.val).path x.val))) = _
  rw [Pair.output_encode hk hd hf _ (Pair.sync_shift G g h.val x.val),
    Pair.product,g.shift_project]
  have he : G.project (g.path ((x.val:ℤ) + h.val)) = G.project (g.rep (x+h)) :=
    G.project_eq.mpr (g.periodic _ _ (by simp only [Int.cast_add,Int.cast_natCast,
      ZMod.natCast_zmod_val]))
  rw [he]
  rfl

theorem pair_model (G : Model d) (hk : k=2 ∨ k=3) (hd : degree G k)
    {l : Z (count G k)} (hl : l ≠ 0) (F : Regular.Readout G) (hF : Pure G k l F) :
    ∃ D : ℕ, ∃ H : Model D, degree H (k-1) ∧
      ∃ ι : ∀ {p : ℕ}, Cycle G p → ℤ → Cycle H p, PairFormula G H ι ∧
      ∃ K : Set (Regular.Readout H), IsCompact K ∧ (∀ R ∈ K, (∫ x, R x ∂H.haar) = 0) ∧
      ∀ {p : ℕ} [NeZero p] (g : Cycle G p) (h : ZMod p), ∃ R ∈ K, ∀ x : ZMod p,
        R (H.project ((ι g h.val).rep x)) =
          conj (F (G.project (g.rep x))) * F (G.project (g.rep (x+h))) := by
  let A := (Pair.output hk hd hF).curry
  refine ⟨Pair.dim G k,Pair.model G k,Pair.model_degree G k hk hd,Pair.cycle G k,
    Pair.formula G k,A '' Set.Icc (0:Vec d) 1,isCompact_Icc.image A.continuous,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact Pair.zero_mean hk hd hF hl a
  · intro p _ g h
    exact ⟨_,⟨_,g.x_mem h.val,rfl⟩,Pair.evaluate hk hd hF g h⟩

#print axioms Pair.evaluate
#print axioms pair_model
end Cyclic.Sharp.Balance
end
