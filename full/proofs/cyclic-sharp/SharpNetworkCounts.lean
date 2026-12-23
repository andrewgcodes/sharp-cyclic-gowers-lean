import SharpNetworkCountsMean

/-! From point distribution to four-cube counts. One finite collection
of original tests suffices for every line offset and every admissible
period. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Coord.Sampling MeasureTheory Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Lines
variable {d : ℕ} {G : Model d}

theorem avoid_lines (S : Finset (Test (cubeModel G 4))) :
    ∃ (T : Finset (Test G)) (v : Param ℤ),
      ∀ {p : ℕ} (g : Cycle G p), Avoid T g.path → ∀ a, Avoid S (raw g a v) := by
  obtain ⟨v,hv⟩ := direction S
  let chooseTest (L : S) := contract L.val v (hv L.val L.property)
  refine ⟨S.attach.image chooseTest,v,?_⟩
  intro p g hg a L hL
  have ht := hg (chooseTest ⟨L,hL⟩) (mem_image_of_mem _ (mem_attach _ _))
  rw [Test.hit,raw_value g L a v (hv L hL)]
  exact ht
end Lines

open Lines

theorem counts_cube {d : ℕ} (G : Model d) (h : Distributed (cubeModel G 4)) :
    Counts G := by
  intro F ε hε
  obtain ⟨S,P,H⟩ := before_center h (cubeReadout F) hε
  obtain ⟨T,v,hv⟩ := avoid_lines S
  refine ⟨T,P,?_⟩
  intro p _ hp hP g hg
  rw [← average g F v,← cube_integral F]
  apply mean_close
  intro b
  apply mean_close
  intro a
  exact H p hp hP _ (raw_curve g (liftParam (a,b)) v) (raw_periodic g _ _) (hv g hg _)

theorem counts (h : ∀ d (G : Model d), Distributed G) {d : ℕ} (G : Model d) : Counts G :=
  counts_cube G (h _ _)

#print axioms Lines.avoid_lines
#print axioms counts_cube
#print axioms counts
end Cyclic.Sharp.Balance
end
