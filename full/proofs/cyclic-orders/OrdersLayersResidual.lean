import OrdersLayersCochainBridge

/-! A moderate alphabet for all residuals. A row can be chosen once
for every value of the discrepancy. On bad cubes we put the residual
equal to zero, so the radius assertion is unconditional. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Moves
open Finset Coefficients Denom.Exact
open scoped Classical
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {L t k d : ℕ} {S : Finset V}

def rowBits (k L : ℕ) := 1 + 2^k*(L+1) + 1 + L*(L+L+1) + 1

lemma row_source (hd : d ≤ L) {v : V} (hv : v ∈ S)
    {f : Word k → V} (hf : ∀ i, Uses L S (f i))
    {U : Fin d → V} (hu : ∀ i, Uses L S (U i))
    {z : Fin d → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2^L) :
    Uses (rowBits k L) S (v - alt f - ev U z) := by
  have h₁ : Uses (2^k*(L+1)) S (alt f) := by
    have h (i : Word k) : Uses L S (((-1:ℤ)^i.card) • f i) := by
      rcases neg_one_pow_eq_or ℤ i.card with he|he
      · rw [he,one_smul]; exact hf _
      rw [he,neg_one_smul]; exact (hf i).neg
    simpa only [card_univ,Word,Fintype.card_finset,Fintype.card_fin,alt] using
      Uses.sum univ (f := fun i => ((-1:ℤ)^i.card) • f i) (fun i _ => h i)
  have h₂ : Uses (L*(L+L+1)) S (ev U z) := by
    have h := Uses.sum univ (f := fun i => z i • U i) (fun i _ => (hu i).zsmul (hz i))
    rw [card_univ,Fintype.card_fin] at h
    exact h.mono (Nat.mul_le_mul_right _ hd)
  exact ((Uses.mem hv).sub h₁).sub h₂

private lemma rowBits_ge (k L : ℕ) : L ≤ rowBits k L := by
  have h := Nat.le_mul_of_pos_left (L+1) (show 0 < 2^k by positivity)
  unfold rowBits
  omega

variable [Module ℚ V] [Fintype H]

theorem residual_rows (B : Balls V) (hL : 2 ≤ L) (hd : d ≤ L)
    (R : Params k H → V) (hr : (Cube.values R).card ≤ 2^L)
    (T : H → V) (U : Fin d → V)
    (hU : ∀ i, Uses L (Cube.values R) (U i)) (hT : ∀ x, Uses L (Cube.values R) (T x)) :
    ∃ (m : V → Fin d → ℤ) (E : Params k H → V),
      (∀ v i, (m v i).natAbs ≤ 2^L) ∧
      (Cube.values E).card ≤ 2^((rowBits k L+1)^17) ∧
      (∀ c, B.near t (E c)) ∧ (∀ c, Uses (rowBits k L) (Cube.values R) (E c)) ∧
      ∀ c, let v := R c - alt (fun w => T (slot w c))
           Thick B t (IBox L U) v → v = ev U (m v) + E c := by
  let P := Thick B t (IBox L U)
  have chooseRow (v : V) : ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^L) ∧
      (P v → B.near t (v - ev U z)) := by
    by_cases h : P v
    · obtain ⟨y,⟨z,hz,rfl⟩,he⟩ := h
      exact ⟨z,hz,fun _ => he⟩
    exact ⟨0,by simp,fun hv => (h hv).elim⟩
  choose m hm he using chooseRow
  let v := fun c => R c - alt (fun w => T (slot w c))
  let E := fun c => if P (v c) then v c - ev U (m (v c)) else 0
  have hsrc (c) : Uses (rowBits k L) (Cube.values R) (E c) := by
    dsimp only [E]
    split
    · exact row_source hd (Cube.value_mem R c) (fun w => hT (slot w c)) hU (hm _)
    exact Uses.zero _ _
  obtain ⟨A,hA,h⟩ := Uses.alphabet (hL.trans (rowBits_ge k L))
    (hr.trans (Nat.pow_le_pow_right (by decide) (rowBits_ge k L)))
  refine ⟨m,E,hm,(card_le_card ?_).trans hA,?_,hsrc,?_⟩
  · intro x hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx
    exact h _ (hsrc c)
  · intro c
    dsimp only [E]
    split
    · exact he _ (by assumption)
    exact B.zero _
  · intro c
    change P (v c) → v c = ev U (m (v c)) + E c
    intro hc
    rw [show E c = v c - ev U (m (v c)) from if_pos hc,add_sub_cancel]

#print axioms row_source
#print axioms residual_rows
end Cyclic.Orders.Agreement.Moves
end
