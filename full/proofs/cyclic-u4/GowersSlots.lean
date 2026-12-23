import GowersDirection

/-! Successive replacements in the prescribed-frequency argument. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

abbrev Slots (d : ℕ) := Finset (Fin d)
abbrev Args (d : ℕ) (H : Type) := Fin d → H

def Bdd {α : Type} (f : α → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

def SlotsBdd (g : Slots d → H → ℂ) : Prop := ∀ w, Bdd (g w)

def dot (w : Slots d) (a : Args d H) : H := ∑ i ∈ w, a i

def form (R : Args d H → ℂ) (g : Slots d → H → ℂ) : ℂ :=
  𝔼 a, 𝔼 x, R a * ∏ w, g w (x + dot w a)

def restAt (R : Args d H → ℂ) (g : Slots d → H → ℂ) (θ : Slots d) (z : H)
    (b : Args d H) : ℂ := R b * ∏ w ∈ univ.erase θ, g w (z + dot w b - dot θ b)

def replaceAt (R : Args d H → ℂ) (g : Slots d → H → ℂ) (θ : Slots d) (z : H) : ℂ :=
  𝔼 b, conj (restAt R g θ z b)

omit [Fintype H] in
theorem restAt_bound {R : Args d H → ℂ} {g : Slots d → H → ℂ} (hR : Bdd R) (hg : SlotsBdd g)
    (θ : Slots d) (z : H) (b : Args d H) : ‖restAt R g θ z b‖ ≤ 1 := by
  rw [restAt, norm_mul, norm_prod]
  exact mul_le_one₀ (hR b) (prod_nonneg (fun _ _ => norm_nonneg _))
    (prod_le_one (fun _ _ => norm_nonneg _) fun w _ => hg w _)

theorem replaceAt_bound {R : Args d H → ℂ} {g : Slots d → H → ℂ} (hR : Bdd R) (hg : SlotsBdd g)
    (θ : Slots d) : Bdd (replaceAt R g θ) := by
  intro z
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  refine expect_le univ_nonempty fun b _ => ?_
  rw [Complex.norm_conj]
  exact restAt_bound hR hg _ _ _

theorem form_slot (R : Args d H → ℂ) (g : Slots d → H → ℂ) (θ : Slots d) (u : H → ℂ) :
    form R (Function.update g θ u) = 𝔼 z, (𝔼 b, restAt R g θ z b) * u z := by
  unfold form
  simp only [expect_mul]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (dot θ b)) _ _ fun x => ?_
  change _ = restAt R g θ (x + dot θ b) b * u (x + dot θ b)
  rw [restAt, ← prod_erase_mul _ _ (mem_univ θ), Function.update_self,
    ← mul_assoc]
  have he (w : Slots d) (hw : w ∈ univ.erase θ) :
      Function.update g θ u w (x + dot w b) = g w (x + dot θ b + dot w b - dot θ b) := by
    rw [Function.update_of_ne (mem_erase.mp hw).1, add_right_comm, add_sub_cancel_right]
  rw [prod_congr rfl he]

theorem slot_CS (R : Args d H → ℂ) {g : Slots d → H → ℂ} (hg : SlotsBdd g) (θ : Slots d) :
    ‖form R g‖^2 ≤ ‖form R (Function.update g θ (replaceAt R g θ))‖ := by
  have he := form_slot R g θ (g θ)
  rw [Function.update_eq_self] at he
  rw [he, form_slot]
  apply le_trans (cs_mean _ _ (hg θ))
  simp only [replaceAt, ← conj_expect, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_expect, Complex.norm_real]
  exact le_abs_self _

theorem slots_iter {R : Args d H → ℂ} {g : Slots d → H → ℂ} (hR : Bdd R)
    (hg : SlotsBdd g) (s : Finset (Slots d)) :
    ∃ g' : Slots d → H → ℂ, SlotsBdd g' ∧
      (∀ θ ∈ s, ∃ G, SlotsBdd G ∧ g' θ = replaceAt R G θ) ∧
      ‖form R g‖^(2^s.card) ≤ ‖form R g'‖ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g,hg,by simp,by simp⟩
  | @insert θ s hθ ih =>
    obtain ⟨f,hf,hr,he⟩ := ih
    refine ⟨Function.update f θ (replaceAt R f θ), ?_, ?_, ?_⟩
    · intro w
      by_cases hw : w = θ
      · rw [hw, Function.update_self]
        exact replaceAt_bound hR hf _
      · rw [Function.update_of_ne hw]
        exact hf _
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw'
      · exact ⟨f,hf,Function.update_self ..⟩
      · rw [Function.update_of_ne (show w ≠ θ by rintro rfl; contradiction)]
        exact hr w hw'
    · rw [card_insert_of_notMem hθ, pow_succ, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) he 2).trans (slot_CS R hf θ)

theorem slots_all {R : Args d H → ℂ} {g : Slots d → H → ℂ} (hR : Bdd R) (hg : SlotsBdd g) :
    ∃ G : Slots d → Slots d → H → ℂ, (∀ θ, SlotsBdd (G θ)) ∧
      ‖form R g‖^(2^(2^d)) ≤ ‖form R (fun θ => replaceAt R (G θ) θ)‖ := by
  obtain ⟨f,_,hr,he⟩ := slots_iter hR hg univ
  choose G hG hh using fun θ => hr θ (mem_univ θ)
  refine ⟨G,hG,?_⟩
  rw [← funext hh]
  simpa [Slots] using he

#print axioms slots_all
end Cyclic.Gowers
