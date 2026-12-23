import SharpDenomThreshold
import SharpCoordChar

/-! Finite-grid cuts by transposed integer maps. The maps are chosen
independently of the modulus, so one support-dependent threshold suffices
for all choices of the two cuts. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise Matrix
set_option autoImplicit false

variable {p d : ℕ}


namespace Denom

def reduce (p : ℕ) (P : Mat d) : Matrix (Fin d) (Fin d) (ZMod p) :=
  P.map (fun a => (a : ZMod p))

def dual (p : ℕ) (P : Mat d) : Endo p d :=
  (reduce p P)ᵀ.mulVecLin.toAddMonoidHom

theorem red_integral (p : ℕ) (P : Mat d) (k : Z d) :
    red p (integral P k) = reduce p P *ᵥ red p k := by
  funext i
  exact (Int.castRingHom (ZMod p)).map_mulVec P k i

variable [NeZero p]

theorem phase_dual (P : Mat d) (k : Z d) (x : Grid p d) :
    phase k (dual p P x) = phase (integral P k) x := by
  rw [phase,phase,char_eq,char_eq,red_integral]
  congr 1
  change red p k ⬝ᵥ (reduce p P)ᵀ *ᵥ x = (reduce p P *ᵥ red p k) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.transpose_transpose]

theorem dual_kills (X : Finset (Z d)) : kills (dual p (projection X)) X := by
  intro k hk x
  rw [phase_dual,kills_integral hk,phase_zero_left]

theorem cuts_above {S : Finset (Z d)} (h : cutHeight S < p) : Cuts p S := by
  intro X hx
  let A := dual p (projection X)
  refine ⟨A,dual_kills X,?_⟩
  intro Y hy
  let B := dual p (projection (second X Y))
  refine ⟨B,?_,combined X Y,?_,cut_above h hx hy,rank_combined X Y S⟩
  · intro k hk x
    change phase k (dual p (projection X) (B x)) = 1
    rw [phase_dual]
    exact dual_kills (second X Y) _ (mem_image_of_mem _ hk) x
  · intro k x
    unfold A B
    rw [phase_dual,phase_dual]
    rfl

end Denom

/-- This threshold also works for composite moduli. -/
theorem clear_cuts_all (S : Finset (Z d)) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p → clear p S ∧ Cuts p S := by
  refine ⟨max (Denom.clearHeight S) (Denom.cutHeight S) + 1,?_⟩
  intro p _ hp
  obtain ⟨ha,hb⟩ := max_lt_iff.mp (Nat.lt_of_succ_le hp)
  exact ⟨Denom.clear_above ha, Denom.cuts_above hb⟩

theorem clear_cuts (S : Finset (Z d)) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], p.Prime → P ≤ p → clear p S ∧ Cuts p S := by
  obtain ⟨P,hP⟩ := clear_cuts_all S
  exact ⟨P,fun p _ _ hp => hP p hp⟩

/-- Single-cut version with the first averaging endomorphism fixed to
the identity, used for the third uniformity norm. -/
def CutsId (p : ℕ) [NeZero p] (S : Finset (Z d)) : Prop :=
  ∀ Y ⊆ diff S, ∃ B : Endo p d, kills B Y ∧
    ∃ T : Z d →+ Z d, (∀ k x, phase k (B x) = phase (T k) x) ∧
      honest p ((diff (diff S)).image T) ∧
      ∀ W : Finset (Z d), rank (S.filter (fun m => T m ∈ W)) ≤ rank Y + rank W

theorem cuts_id (p : ℕ) [NeZero p] (S : Finset (Z d)) (h : Cuts p S) : CutsId p S := by
  obtain ⟨A,_,ha⟩ := h ∅ (empty_subset _)
  intro Y hy
  obtain ⟨B,hb,T,hT,ht,hW⟩ := ha Y hy
  refine ⟨A.comp B,hb,T,hT,ht,fun W => ?_⟩
  simpa only [rank_empty,zero_add] using hW W

theorem clear_cuts_id (S : Finset (Z d)) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], p.Prime → P ≤ p → clear p S ∧ CutsId p S := by
  obtain ⟨P,hP⟩ := clear_cuts S
  refine ⟨P,?_⟩
  intro p _ hp ht
  obtain ⟨hc,h⟩ := hP p hp ht
  exact ⟨hc,cuts_id p S h⟩

#print axioms Denom.phase_dual
#print axioms clear_cuts_all
#print axioms clear_cuts
#print axioms cuts_id
#print axioms clear_cuts_id

end Cyclic.Sharp
end
