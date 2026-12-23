import OrdersDenomGrid

/-! A pattern chooses an arbitrary set of step slots which may be small.
The first slot is always small and has its own accuracy-dependent radius.
All other slots outside the pattern retain their actual edge values. -/
noncomputable section
namespace Cyclic.Orders.Flag.Denominators
open Finset Function NearFour NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {r m d p Q : ℕ} {R S ζ : ℝ}

def fill (I : Finset (Fin r)) (y : Fin r → Vec m)
    (u : Option ↥I → Vec m) : Fin r → Vec m :=
  fun j => if hj : j ∈ I then u (some ⟨j,hj⟩) else y j

lemma fill_none (I : Finset (Fin r)) (y : Fin r → Vec m)
    (u : Option ↥I → Vec m) (a : Vec m) :
    fill I y (update u none a) = fill I y u := by
  funext j
  by_cases hj : j ∈ I <;> simp [fill,hj]

lemma fill_some (I : Finset (Fin r)) (y : Fin r → Vec m)
    (u : Option ↥I → Vec m) (j : ↥I) (a : Vec m) :
    fill I y (update u (some j) a) = update (fill I y u) j.val a := by
  funext k
  by_cases hk : k = j.val
  · subst k
    simp [fill,j.property]
  rw [update_of_ne hk]
  by_cases ht : k ∈ I
  · have hn : (⟨k,ht⟩ : ↥I) ≠ j := fun he => hk (congrArg Subtype.val he)
    simp [fill,ht,hn]
  simp [fill,ht]

lemma separate_fill (I : Finset (Fin r)) (y : Fin r → Vec m)
    (F : Vec m → (Fin r → Vec m) → ℝ)
    (hl : ∀ a b z, F (a+b) z = F a z + F b z)
    (hv : ∀ l z j a b, F l (update z j (a+b)) = F l (update z j a) + F l (update z j b)) :
    DenomGrid.Separate (fun u : Option ↥I → Vec m => F (u none) (fill I y u)) := by
  unfold DenomGrid.Separate
  rw [Subsingleton.elim (fun a b : Option ↥I => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Option ↥I))]
  intro u i a b
  cases i with
  | none => simp only [update_self,fill_none,hl]
  | some i =>
    simp only [update_of_ne (show (none : Option ↥I) ≠ some i by simp),fill_some]
    exact hv _ _ _ _ _

lemma raise_den {x : ℝ} {n q : ℕ} (h : n ∣ q)
    (ha : ∃ a : ℤ, |(n:ℝ) * x - a| ≤ n * ζ) :
    ∃ a : ℤ, |(q:ℝ) * x - a| ≤ q * ζ := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨a,ha⟩ := ha
  refine ⟨k * a,?_⟩
  rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (n:ℝ) k,
    mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

variable [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}

theorem pattern (I : Finset (Fin r)) (y : Fin r → Vec m)
    (F : Vec m → (Fin r → Vec m) → ℝ)
    (hl : ∀ a b z, F (a+b) z = F a z + F b z)
    (hv : ∀ l z j a b, F l (update z j (a+b)) = F l (update z j a) + F l (update z j b))
    (hQ : 0 < Q) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hR : 0 ≤ R) (hR' : R < 1/2) (hS : 0 ≤ S) (hS' : S < 1/2)
    (h : ∀ l z, smallActive γ χ R l → (∀ j ∈ I, smallActive γ χ S (z j)) →
      (∀ j ∉ I, z j = y j) → DenomGrid.Near Q ζ (F l z)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^(2^(r+1)) ∧
      ∀ l z, smallActive γ χ (R/Q) l → (∀ j ∈ I, smallActive γ χ (S/Q) (z j)) →
      (∀ j ∉ I, z j = y j) → ∃ a : ℤ, |(q:ℝ) * F l z - a| ≤ q * ζ := by
  let W : Option ↥I → ℝ := fun i => i.elim R (fun _ => S)
  have hw : ∀ i, 0 ≤ W i ∧ W i < 1/2 := by
    rintro (_|j)
    · exact ⟨hR,hR'⟩
    exact ⟨hS,hS'⟩
  have hh (u : Option ↥I → Vec m) (hu : ∀ i, smallActive γ χ (W i) (u i)) :
      DenomGrid.Near Q ζ (F (u none) (fill I y u)) := by
    refine h _ _ (hu none) ?_ ?_
    · intro j hj
      rw [fill,dif_pos hj]
      exact hu (some ⟨j,hj⟩)
    intro j hj
    simp [fill,hj]
  obtain ⟨q,hq,hb,ht⟩ := DenomGrid.active _ (separate_fill I y F hl hv) W hQ hζ hw hh
  rw [Fintype.card_option,Fintype.card_coe] at hb
  have hI : I.card ≤ r := (card_le_univ _).trans (Fintype.card_fin r).le
  refine ⟨q,hq,hb.trans (Nat.pow_le_pow_right hQ
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hI))),?_⟩
  intro l z h1 h2 h3
  let u : Option ↥I → Vec m := fun i => i.elim l (fun j => z j.val)
  have he : fill I y u = z := by
    funext j
    by_cases hj : j ∈ I
    · rw [fill,dif_pos hj]; rfl
    simp [fill,hj,h3 j hj]
  have hu : ∀ i, smallActive γ χ (W i / Q) (u i) := by
    rintro (_|j)
    · exact h1
    exact h2 j.val j.property
  have hv' := ht u hu
  rw [he] at hv'
  exact hv'

#print axioms pattern
end Cyclic.Orders.Flag.Denominators
end
