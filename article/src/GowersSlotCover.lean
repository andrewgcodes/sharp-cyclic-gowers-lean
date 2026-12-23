import GowersSlots

/-!
An input factor that is invariant along one translation can be grouped
with all others invariant along the same translation. For replaced slots
we use independent auxiliary copies of the increment tuple, one per slot.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

section
variable {V A : Type} [AddCommGroup V] [AddCommGroup A]

def Covered (r : Fin d → A →+ V) (f : V → ℂ) : Prop :=
  ∃ G : Fin d → V → ℂ, (∀ i, Bdd (G i)) ∧
    (∀ i x t, G i (x+r i t) = G i x) ∧ ∀ x, f x = ∏ i, G i x

variable {r : Fin d → A →+ V} {f g : V → ℂ}

theorem Covered.one (r : Fin d → A →+ V) : Covered r (fun _ => 1) :=
  ⟨fun _ _ => 1,fun _ _ => norm_one.le,fun _ _ _ => rfl,fun _ => (prod_const_one).symm⟩

theorem Covered.of_invariant (i : Fin d) (hf : Bdd f)
    (he : ∀ x t, f (x+r i t) = f x) : Covered r f := by
  refine ⟨fun j x => if j = i then f x else 1,?_,?_,?_⟩
  · intro j x
    dsimp only
    split
    · exact hf _
    · exact norm_one.le
  · intro j x t
    by_cases h : j = i <;> simp [h,he]
  · intro x
    simp

theorem Covered.mul (hf : Covered r f) (hg : Covered r g) :
    Covered r (fun x => f x * g x) := by
  obtain ⟨F,hF,hf1,hf2⟩ := hf
  obtain ⟨G,hG,hg1,hg2⟩ := hg
  refine ⟨fun i x => F i x * G i x, fun i x => ?_, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ (hF i x) (norm_nonneg _) (hG i x)
  · intro i x t
    simp only [hf1,hg1]
  · intro x
    simp only [hf2,hg2,prod_mul_distrib]

theorem Covered.prod {ι : Type} (s : Finset ι) (F : ι → V → ℂ) (h : ∀ i ∈ s, Covered r (F i)) :
    Covered r (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one r
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Covered.bound [Fintype V] [Fintype A] (hf : Covered r f) (g : V → ℂ) :
    ‖𝔼 x, g x * f x‖ ^ (2^d) ≤
    ‖𝔼 h : Fin d → A, 𝔼 x, cube (fun _ => g) (fun i => r i (h i)) x‖ := by
  obtain ⟨F,hF,h1,h2⟩ := hf
  simp only [h2]
  exact directions r _ F hF h1

end

abbrev SlotSpace (d : ℕ) (H : Type) := Args d H × H × (Slots d → Args d H)

section
omit [Fintype H]

theorem dot_add (w : Slots d) (a b : Args d H) : dot w (a+b) = dot w a + dot w b := by
  simp [dot, sum_add_distrib]

theorem dot_single (w : Slots d) (j : Fin d) (x : H) :
    dot w (Pi.single j x) = if j ∈ w then x else 0 := by
  classical
  simp [dot, Pi.single_apply]

def baseMove : Args d H →+ SlotSpace d H where
  toFun t := (t,0,0)
  map_add' _ _ := by simp
  map_zero' := by simp

def dirAux (j : Fin d) (t : Args d H) (θ : Slots d) : Args d H :=
  Pi.single j (if j ∈ θ then dot θ t else -dot θ t)

def sideMove (j : Fin d) : Args d H →+ SlotSpace d H where
  toFun t := (t,0,dirAux j t)
  map_zero' := by
    have he : dirAux j (0 : Args d H) = 0 := by
      funext θ
      simp [dirAux,dot]
    simp [he]
  map_add' t u := by
    have he : dirAux j (t+u) = dirAux j t + dirAux j u := by
      funext θ
      simp only [dirAux, Pi.add_apply, dot_add]
      split <;> simp [Pi.single_add, add_comm]
    simp [he]

def slotMoves : Fin (d+1) → Args d H →+ SlotSpace d H := Fin.cons baseMove sideMove

@[simp] theorem slotMoves_fst (i : Fin (d+1)) (t : Args d H) : (slotMoves i t).1 = t := by
  cases i using Fin.cases <;> simp [slotMoves, sideMove, baseMove]

def slotArg (θ w : Slots d) (z : SlotSpace d H) : H :=
  z.2.1 + dot θ z.1 + dot w (z.2.2 θ) - dot θ (z.2.2 θ)

theorem slotArg_invariant (θ w : Slots d) (hne : w ≠ θ) :
    ∃ j : Fin d, ∀ (z : SlotSpace d H) (t : Args d H),
      slotArg θ w (z + slotMoves j.succ t) = slotArg θ w z := by
  have hh : ∃ j, ¬ (j ∈ w ↔ j ∈ θ) := by
    by_contra! he
    exact hne (Finset.ext he)
  obtain ⟨j,hj⟩ := hh
  refine ⟨j,fun z t => ?_⟩
  simp only [slotArg, slotMoves, Fin.cons_succ, sideMove, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zero, dot_add, dirAux, dot_single]
  by_cases hw : j ∈ w <;> by_cases hθ : j ∈ θ <;> simp [hw,hθ] at hj ⊢ <;> abel

def slotValue (R : Args d H → ℂ) (G : Slots d → Slots d → H → ℂ)
    (θ : Slots d) (z : SlotSpace d H) : ℂ :=
  conj (restAt R (G θ) θ (z.2.1 + dot θ z.1) (z.2.2 θ))

theorem slotCovered {R : Args d H → ℂ} (hR : Bdd R) {G : Slots d → Slots d → H → ℂ}
    (hG : ∀ θ, SlotsBdd (G θ)) (θ : Slots d) : Covered slotMoves (slotValue R G θ) := by
  unfold slotValue restAt
  simp only [map_mul, map_prod]
  apply Covered.mul
  · apply Covered.of_invariant 0
    · intro z
      rw [Complex.norm_conj]
      exact hR _
    · intro z t
      simp [slotMoves,baseMove]
  · apply Covered.prod (univ.erase θ)
      (fun w z => conj (G θ w (slotArg θ w z)))
    intro w hw
    obtain ⟨j,hj⟩ := slotArg_invariant (H := H) θ w (mem_erase.mp hw).1
    apply Covered.of_invariant j.succ
    · intro z
      rw [Complex.norm_conj]
      exact hG _ _ _
    · intro z t
      rw [hj]

end
#print axioms slotCovered
end Cyclic.Gowers
