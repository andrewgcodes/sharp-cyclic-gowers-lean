import SharpControlFrameModel
import SharpNetworkSplitReal
import SharpDenomBalanceLabels

/-!
# Isolating an integer character by a unimodular matrix

Split the integer lattice over the actual image of a single row. Reindex
the one active coordinate to any prescribed position, retaining the
nonzero integer multiplier from the image rather than assuming primitivity.
-/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Matrix
set_option autoImplicit false
variable {d r s : ℕ}

def arrange (e : Fin r ⊕ Fin s ≃ Fin d) : Vec d ≃ₗ[ℝ] Vec r × Vec s :=
  (LinearEquiv.funCongrLeft ℝ ℝ e).trans
    (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ))

lemma arrange_int (e : Fin r ⊕ Fin s ≃ Fin d) (x : Vec d) :
    integral x ↔ integral (arrange e x).1 ∧ integral (arrange e x).2 := by
  constructor
  · exact fun hx => ⟨fun i => hx (e (.inl i)),fun j => hx (e (.inr j))⟩
  rintro ⟨h₁,h₂⟩ i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact h₁ j
  | inr j => exact h₂ j

lemma arrange_at (e : Fin r ⊕ Fin s ≃ Fin d) (x : Vec d) (i : Fin r) :
    (arrange e x).1 i = x (e (.inl i)) := rfl

lemma split_int {M : Matrix (Fin 1) (Fin d) ℤ} (u : Split M) (x : Vec d) :
    integral x ↔ integral (u.realEquiv x).1 ∧ integral (u.realEquiv x).2 := by
  constructor
  · intro hx
    choose a ha using hx
    rw [show x = Split.cast a from funext ha,u.real_cast]
    exact ⟨integral_realZ _,integral_realZ _⟩
  rintro ⟨h₁,h₂⟩
  choose a ha using h₁
  choose b hb using h₂
  have he : u.realEquiv x = (Split.cast a,Split.cast b) := Prod.ext (funext ha) (funext hb)
  rw [← u.realEquiv.symm_apply_apply x,he,u.real_cast_symm]
  exact integral_realZ _

lemma place_equiv (h : r + s = d) (i : Fin r) (j : Fin d) :
    ∃ e : Fin r ⊕ Fin s ≃ Fin d, e (.inl i) = j := by
  let e : Fin r ⊕ Fin s ≃ Fin d := Fintype.equivOfCardEq (by simp [h])
  exact ⟨e.trans (Equiv.swap (e (.inl i)) j),Equiv.swap_apply_left _ _⟩

theorem isolate (l : Z d) (hl : l ≠ 0) (j : Fin d) :
    ∃ (E : Vec d ≃ₗ[ℝ] Vec d) (c : ℤ), c ≠ 0 ∧
      (∀ x, integral (E x) ↔ integral x) ∧ ∀ x, pairing l (E x) = c * x j := by
  let M : Matrix (Fin 1) (Fin d) ℤ := Matrix.of fun _ i => l i
  let u := Split.choose M
  have hne : ∃ i : Fin d, (M *ᵥ Pi.single i 1) 0 ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hl
    refine ⟨i,?_⟩
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply,M] using hi
  have hpos : 0 < M.rank := by
    by_contra! he
    obtain ⟨i,hi⟩ := hne
    have hz : (u.intEquiv (Pi.single i 1)).1 = 0 :=
      funext fun a => by have := a.isLt;omega
    exact hi (congrFun ((u.kernel _).mpr hz) _)
  have hu : M.rank ≤ 1 := by simpa using M.rank_le_card_height
  let a : Fin M.rank := ⟨0,hpos⟩
  have hst : ∀ i : Fin M.rank, i = a := fun i => Fin.ext (by dsimp [a];omega)
  obtain ⟨e,he⟩ := place_equiv (s := d-M.rank)
    (Nat.add_sub_of_le (by simpa using M.rank_le_card_width)) a j
  let E := (arrange e).trans u.realEquiv.symm
  let c := u.active 0 a
  have hrow (x : Vec d) : pairing l (E x) = c * x j := by
    have ht := congrFun (u.real_factor (E x)) 0
    rw [show u.realEquiv (E x) = arrange e x from u.realEquiv.apply_symm_apply _] at ht
    change pairing l (E x) = ∑ i, ((u.active 0 i : ℤ):ℝ) * (arrange e x).1 i at ht
    rw [Finset.sum_eq_single a,arrange_at,he] at ht
    · exact ht
    · exact fun i _ hn => (hn (hst i)).elim
    · simp
  refine ⟨E,c,?_,?_,hrow⟩
  · intro hc
    apply hl
    funext i
    have ht := hrow (E.symm (axis i 1))
    rw [E.apply_symm_apply,hc] at ht
    simpa [pairing,axis] using ht
  intro x
  rw [split_int u (E x),show u.realEquiv (E x) = arrange e x from u.realEquiv.apply_symm_apply _]
  exact (arrange_int e x).symm

#print axioms isolate
end Cyclic.Sharp.Balance
