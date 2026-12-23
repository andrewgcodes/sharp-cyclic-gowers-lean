import DenomExactRows

/-! A product of column lists and the corresponding bound for a vector
whose coordinates use potentially different local denominators. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


variable {r : ℕ}

def flatten {X : Type} (P : Fin r → Fin d → X) (k : Fin (r*d)) : X :=
  P (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem ev_flatten (P : Fin r → Fin d → V) (z : Fin r → Fin d → ℤ) :
    ev (flatten P) (flatten z) = ∑ i, ev (P i) (z i) := by
  unfold ev
  rw [← Fintype.sum_prod_type' (fun i j => z i j • P i j)]
  exact finProdFinEquiv.symm.sum_comp (fun u : Fin r × Fin d => z u.1 u.2 • P u.1 u.2)

theorem flatten_row (P : Fin r → Fin d → V) (i : Fin r) {z : Fin d → ℤ}
    (hz : ∀ j, (z j).natAbs ≤ 2^b) :
    ∃ w : Fin (r*d) → ℤ, (∀ j, (w j).natAbs ≤ 2^b) ∧ ev (flatten P) w = ev (P i) z := by
  let w := fun k : Fin r => if k = i then z else 0
  have hw (k j) : (w k j).natAbs ≤ 2^b := by
    by_cases he : k = i
    · simp only [w,he,if_true]
      exact hz j
    · simp [w,he]
  refine ⟨flatten w,fun _ => hw _ _,?_⟩
  rw [ev_flatten,Fintype.sum_eq_single i]
  · simp [w]
  · intro k hk
    simp [ev,w,hk]

theorem IBox.flatten {P : Fin r → Fin d → V} (i : Fin r) {v : V} (h : IBox b (P i) v) :
    IBox b (Exact.flatten P) v := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,he⟩ := flatten_row P i hz
  exact ⟨w,hw,he.symm⟩

theorem RBox.flatten {P : Fin r → Fin d → V} (i : Fin r) {v : V} (h : RBox b (P i) v) :
    RBox b (Exact.flatten P) v := by
  obtain ⟨D,z,hp,hd,hz,he⟩ := h
  obtain ⟨w,hw,hw'⟩ := flatten_row P i hz
  exact ⟨D,w,hp,hd,hw,he.trans hw'.symm⟩

theorem RBox.sum {X : Type} (s : Finset X) (P : Fin d → V) (f : X → V)
    (hf : ∀ i ∈ s, RBox b P (f i)) :
    RBox ((b+1)*s.card) P (∑ i ∈ s, f i) := by
  apply near_box
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact (words b P).zero _
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, add_comm s.card]
    exact (words b P).triangle (near_one (hf i (mem_insert_self _ _)))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem RBox.single {P : Fin d → V} {v : V} (i : Fin r) (h : RBox b P v) :
    RBox b (fun j => (Pi.single i (P j) : Fin r → V)) (Pi.single i v) := by
  obtain ⟨D,z,hp,hd,hz,he⟩ := h
  refine ⟨D,z,hp,hd,hz,?_⟩
  ext k
  by_cases hk : k = i
  · subst k
    simpa [ev] using he
  · simp [ev,hk]

theorem RBox.vec (P : Fin d → V) (f : Fin r → V) (hf : ∀ i, RBox b P (f i)) :
    RBox ((b+1)*r) (Exact.flatten
      (fun i j => Pi.single i (P j) : Fin r → Fin d → (Fin r → V))) f := by
  let U := (fun i j => Pi.single i (P j) : Fin r → Fin d → (Fin r → V))
  let g := fun i => (Pi.single i (f i) : Fin r → V)
  have hs (i) (_ : i ∈ (univ : Finset (Fin r))) : RBox b (Exact.flatten U) (g i) :=
    RBox.flatten (P := U) i ((hf i).single i)
  have he : ∑ i, g i = f := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j f
  simpa only [card_univ,Fintype.card_fin,he] using RBox.sum univ (Exact.flatten U) g hs

#print axioms RBox.flatten
#print axioms RBox.vec
end Cyclic.Denom.Exact
end
