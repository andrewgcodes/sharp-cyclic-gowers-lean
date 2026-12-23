import OrdersNetworkCountsMean

/-! From point distribution to cube counts at every order. One finite collection
of original tests suffices for every line offset and every admissible
period. -/

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sampling MeasureTheory Finset
open Sharp.Vertical (pairing)
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Lines
variable {d arity : ℕ} {G : Model d}

theorem avoid_lines (S : Finset (Test (cubeModel G arity))) :
    ∃ (T : Finset (Test G)) (v : Param arity ℤ),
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

theorem counts_cube {d : ℕ} (G : Model d) (arity : ℕ) (h : Distributed (cubeModel G arity)) :
    Counts G arity := by
  intro F ε hε
  obtain ⟨S,P,H⟩ := before_center h (cubeReadout arity F) hε
  obtain ⟨T,v,hv⟩ := avoid_lines S
  refine ⟨T,P,?_⟩
  intro p _ hp hP g hg
  rw [← average g F v,← cube_integral arity F]
  apply mean_close
  intro b
  apply mean_close
  intro a
  exact H p hp hP _ (raw_curve g (liftParam (a,b)) v) (raw_periodic g _ _) (hv g hg _)

theorem counts (h : ∀ d (G : Model d), Distributed G) {d : ℕ} (G : Model d) (s : ℕ) : Counts G s :=
  counts_cube G s (h _ _)

#print axioms Lines.avoid_lines
#print axioms counts_cube
#print axioms counts
end Cyclic.Orders.Nil.Balance
end
