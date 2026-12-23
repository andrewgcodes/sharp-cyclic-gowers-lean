import OrdersFibreDigits
import OrdersDescentChord

/-! Independent labelling on distinct vertices of a cube. The collision
cost counts unordered pairs and the digit loss is exactly one factor
of three per vertex. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

open Chord CyclicSampling

def distinct (x : Params k H) := Function.Injective fun w => slot w x

theorem pair_eq {v w : Word k} (hv : v ≠ w) :
    Cube.pr (fun x : Params k H => slot v x = slot w x) = 1 / size H := by
  have hs : Function.Surjective (fun x : Params k H => slot v x - slot w x) := by
    intro u
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ v ↔ i ∈ w) :=
      by by_contra! h; exact hv (Finset.ext h)
    refine ⟨(pulse i (if i ∈ v then u else -u),0),?_⟩
    simp only [gap_eq,sample_pulse]
    by_cases h : i ∈ v
    · have h' : i ∉ w := fun he => hi (iff_of_true h he)
      simp [h,h']
    · have h' : i ∈ w := by by_contra he; exact hi (iff_of_false h he)
      simp [h,h']
  simpa only [sub_eq_zero] using uniform_fibre _ (gap_add w v) hs (0:H)

theorem collisions (k : ℕ) (H : Type) [AddCommGroup H] [Fintype H] :
    Cube.pr (fun x : Params k H => ¬distinct x) ≤ (Nat.choose (2^k) 2:ℝ) / size H := by
  let P := fun (s : {s : Finset (Word k) // s.card = 2}) (x : Params k H) =>
    ∀ v ∈ s.val, ∀ w ∈ s.val, slot v x = slot w x
  have hp (s) : Cube.pr (P s) ≤ 1 / size H := by
    obtain ⟨v,w,hvw,h⟩ := card_eq_two.mp s.property
    apply le_trans _ (pair_eq hvw).le
    exact Cube.pr_mono fun _ hx => hx v (by simp [h]) w (by simp [h])
  have h := Cube.pr_union_bound (P := P) hp
  simp only [size,Fintype.card_finset_len,Word,Fintype.card_finset,Fintype.card_fin,
    ← mul_div_assoc,mul_one] at h
  apply le_trans _ h
  apply Cube.pr_mono
  intro x hx
  unfold distinct Function.Injective at hx
  push Not at hx
  obtain ⟨v,w,he,hn⟩ := hx
  refine ⟨⟨{v,w},card_eq_two.mpr ⟨v,w,hn,rfl⟩⟩,?_⟩
  simp [P,he]

theorem lift_success {A : H → Prop} {ξ : H → ZMod p} {x : Params k H}
    (hx : exactCube A ξ x) (hd : distinct x) :
    1/(3:ℝ)^(2^k) ≤ Cube.pr (fun r : H → ZMod 3 => exactCube A (liftFreq ξ r) x) := by
  obtain ⟨v,hv⟩ := assign (fun w => ξ (slot w x)) hx.2
  have hs : Function.Surjective (fun (r : H → ZMod 3) w => r (slot w x)) :=
    Function.Injective.surjective_comp_right hd
  have hu := uniform_fibre _ (fun _ _ => rfl) hs v
  simp only [size, Fintype.card_fun, Word,Fintype.card_finset,Fintype.card_fin,
    ZMod.card, Nat.cast_pow,Nat.cast_ofNat] at hu
  rw [← hu]
  apply Cube.pr_mono
  intro r hr
  subst v
  exact ⟨hx.1,hv⟩

theorem exists_lift (k : ℕ) (A : H → Prop) (ξ : H → ZMod p) :
    ∃ r : H → ZMod 3,
      (Cube.pr (exactCube (d := k) A ξ) - (Nat.choose (2^k) 2:ℝ) / size H) / 3^(2^k)
        ≤ Cube.pr (exactCube (d := k) A (liftFreq ξ r)) := by
  let S := fun x : Params k H => exactCube A ξ x ∧ distinct x
  let P := fun (x : Params k H) (r : H → ZMod 3) => exactCube A (liftFreq ξ r) x
  have hd : Cube.pr (exactCube (d := k) A ξ) - (Nat.choose (2^k) 2:ℝ) / size H ≤ Cube.pr S :=
    Cube.pr_replace le_rfl (collisions k H)
  have hm := Cube.pr_partial S P (b := 1 / (3:ℝ)^(2^k)) fun _ h => lift_success h.1 h.2
  have he : (Cube.pr (exactCube (d := k) A ξ) - (Nat.choose (2^k) 2:ℝ) / size H) /
      3^(2^k) ≤ 𝔼 r, Cube.pr (exactCube (d := k) A (liftFreq ξ r)) := by
    rw [div_eq_mul_one_div]
    apply le_trans (mul_le_mul_of_nonneg_right hd (by positivity))
    apply hm.trans
    rw [pr_expect, ← univ_product_univ, expect_product, expect_comm]
    simp only [pr_expect, P, le_refl]
  obtain ⟨r,_,hr⟩ := exists_le_of_le_expect univ_nonempty he
  exact ⟨r,hr⟩

#print axioms collisions
#print axioms exists_lift
end Cyclic.Orders.Fibre
end
