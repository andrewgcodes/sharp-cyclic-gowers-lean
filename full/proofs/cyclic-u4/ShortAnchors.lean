import ShortAnchorRank

/-! §7.4, independent lists. The output list contains W and the
columns of a bounded number of actual first lists. Its length is
independent of the coefficient height used for the test. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short
open Network
set_option autoImplicit false

variable {X Y V : Type} [AddCommGroup V] [Module ℚ V] {d n k : ℕ}

theorem apply_columns (F : (Fin d → ℚ) →ₗ[ℚ] V) (u : Fin d → ℚ) :
    F u = ∑ j, u j • F (Pi.single j 1) := by
  have he : ∑ j, u j • (Pi.single j 1 : Fin d → ℚ) = u := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single]
  exact (congrArg F he).symm.trans (by simp [map_sum])

namespace Anchor

/-- Concatenation preserves the original rational boxes at every height. -/
theorem concatenate (L : X → (Fin d → ℚ) →ₗ[ℚ] V) (W : Fin k → V)
    (E : Finset X) (hE : E.card ≤ 10*d) :
    ∃ U : Fin (k+20*(d+1)*d) → V, (∀ x M, Box M W x → Box M U x) ∧
      ∀ x ∈ E, ∀ u M, SmallVec M u → Box M U (L x u) := by
  let I := Fin k ⊕ (E × Fin d)
  have hc : Fintype.card I ≤ Fintype.card (Fin (k+20*(d+1)*d)) := by
    simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : E.card ≤ 20*(d+1))) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let F : I → V := Sum.elim W (fun p => L p.1.1 (Pi.single p.2 1))
  let U := Function.extend e F (fun _ => 0)
  have hU (i) : U (e i) = F i := e.injective.extend_apply _ _ _
  refine ⟨U,?_,?_⟩
  · let t : Fin k ↪ Fin (k+20*(d+1)*d) := ⟨fun i => e (.inl i),fun _ _ h =>
      Sum.inl.inj (e.injective h)⟩
    exact fun _ _ h => box_embed t (fun i => hU (.inl i)) h
  · intro x hx u M hu
    let t : Fin d ↪ Fin (k+20*(d+1)*d) := ⟨fun j => e (.inr (⟨x,hx⟩,j)),fun _ _ h =>
      congrArg Prod.snd (Sum.inr.inj (e.injective h))⟩
    rw [apply_columns]
    exact box_embed t (fun i => hU (.inr (⟨x,hx⟩,i))) (box_eval hu _)

def vectors (n : ℕ) (L : X → (Fin d → ℚ) →ₗ[ℚ] V) (L' : Y → (Fin d → ℚ) →ₗ[ℚ] V)
    (W : Fin k → V) (x : X) (y : Y) : Set (Fin d → ℚ) :=
  {v | SmallVec (2^n) v ∧ ∃ u, SmallVec (2^n) u ∧ Box (2^n) W (L x u - L' y v)}

theorem final_bound (hn : 2 ≤ n) :
    2^(n^30) * 2^(n^30) + 2^(n^30) * 2^(n^30) ≤ 2^(n^60) := by
  have h4 : 4 ≤ n^30 := (show 4 ≤ n^2 from Nat.pow_le_pow_left hn 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [← pow_add,← mul_two,← pow_succ,show n^60 = (n^30)^2 by ring]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem covered {l : ℕ} (hn : 2 ≤ n) (hd : d ≤ n)
    (L : X → (Fin d → ℚ) →ₗ[ℚ] V) (L' : Y → (Fin d → ℚ) →ₗ[ℚ] V)
    (W : Fin k → V) (U : Fin l → V) (E : Finset X)
    (hw : ∀ w M, Box M W w → Box M U w)
    (hu : ∀ x ∈ E, ∀ u M, SmallVec M u → Box M U (L x u))
    (x : X) (y : Y) (h : covers (vectors n L L' W) E x y) :
    ∀ u v, SmallVec (2^n) u → SmallVec (2^n) v →
      Box (2^n) W (L x u - L' y v) → Box (2^(n^60)) U (L x u) := by
  let S : Set (Fin d → ℚ) := {v | ∃ a ∈ E, v ∈ vectors n L L' W a y}
  have hs (v : S) : SmallVec (2^n) v.val := by
    obtain ⟨_,_,hv⟩ := v.2
    exact hv.1
  have hD (v : S) : Box (2^(n^6)) U (L' y v.val) := by
    obtain ⟨a,ha,_,u,hsmall,hbox⟩ := v.2
    have hb := box_sub_bits hn (hu a ha u _ hsmall) (hw _ _ hbox)
    rw [sub_sub_cancel] at hb
    exact box_bits_mono hb (Nat.pow_le_pow_right (by omega) (by decide))
  intro u v h₁ h₂ he
  have hv : v ∈ Submodule.span ℚ (Set.range (Subtype.val : S → Fin d → ℚ)) := by
    rw [Subtype.range_coe]
    exact h v ⟨h₂,u,h₁,he⟩
  have h' := span_box hn hd (Subtype.val : S → Fin d → ℚ) hs (L' y) U hD v hv h₂
  have hh := box_add (box_bits_mono (hw _ _ he) (Nat.le_self_pow (by decide : 30 ≠ 0) n)) h'
  rw [sub_add_cancel] at hh
  exact box_mono hh (final_bound hn)

end Anchor

open Anchor

variable [Fintype X] [Fintype Y]

/-- Strong form with an arbitrary law on the second label and a guarantee
for every first label, using one choice of the output list. -/
theorem anchors_each (hn : 2 ≤ n) (hd : d ≤ n) (p : Law Y)
    (L : X → (Fin d → ℚ) →ₗ[ℚ] V) (L' : Y → (Fin d → ℚ) →ₗ[ℚ] V) (W : Fin k → V) :
    ∃ U : Fin (k+20*(d+1)*d) → V, (∀ x M, Box M W x → Box M U x) ∧
      ∀ x, 9/10 ≤ p.probability (fun y => ∀ u v, SmallVec (2^n) u → SmallVec (2^n) v →
        Box (2^n) W (L x u - L' y v) → Box (2^(n^60)) U (L x u)) := by
  obtain ⟨E,hE,hcov⟩ := Anchor.select (vectors n L L' W) p
  obtain ⟨U,hW,hU⟩ := concatenate L W E hE
  exact ⟨U,hW,fun x => (hcov x).trans
    (p.probability_mono fun y => Anchor.covered hn hd L L' W U E hW hU x y)⟩

theorem anchors [Nonempty X] [Nonempty Y] (hn : 2 ≤ n) (hd : d ≤ n)
    (L : X → (Fin d → ℚ) →ₗ[ℚ] V) (L' : Y → (Fin d → ℚ) →ₗ[ℚ] V) (W : Fin k → V) :
    ∃ U : Fin (k+20*(d+1)*d) → V, (∀ x M, Box M W x → Box M U x) ∧
      9/10 ≤ Cube.pr (fun p : X × Y => ∀ u v, SmallVec (2^n) u → SmallVec (2^n) v →
        Box (2^n) W (L p.1 u - L' p.2 v) → Box (2^(n^60)) U (L p.1 u)) := by
  obtain ⟨U,hW,hU⟩ := anchors_each hn hd (Law.unif Y) L L' W
  exact ⟨U,hW,Cube.pr_fubini (fun x y => ∀ u v, SmallVec (2^n) u → SmallVec (2^n) v →
    Box (2^n) W (L x u - L' y v) → Box (2^(n^60)) U (L x u)) hU⟩

#print axioms Anchor.concatenate
#print axioms Anchor.covered
#print axioms anchors_each
#print axioms anchors

end Cyclic.Short
end
