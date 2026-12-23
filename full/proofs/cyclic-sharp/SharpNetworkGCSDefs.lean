import SharpGowersTwistDefs
import GowersCS

/-! Mixed twisted Haar cubes. Unit phases may change from vertex to vertex
provided that each two-dimensional face has trivial multiplicative difference. -/

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

abbrev Corner := Finset (Fin 3)
abbrev Family (d : ℕ) := Corner → Vec d → ℂ
abbrev Phases (d : ℕ) := Corner → Z d → ℂ
abbrev Directions (d : ℕ) := Fin 3 → Torus d

def mixedMean (F : Family d) : ℂ :=
  ∫ h, ∫ a, ∫ b, ∫ x,
    Gowers.cube F ![Ext.rep h,Ext.rep a,Ext.rep b] (Ext.rep x)
    ∂haar d ∂haar d ∂haar d ∂haar d

def Affine (θ : Phases d) : Prop :=
  ∀ (w : Corner) (i j : Fin 3) (n : Z d), i ≠ j →
    θ w n * θ (insert i (insert j w)) n = θ (insert i w) n * θ (insert j w) n

structure Regular (F : Family d) : Prop where
  meas : ∀ w, Measurable (F w)
  bounded : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C

structure Mixed (B : Vec d → Vec d → ℝ) (θ : Phases d) (F : Family d) : Prop extends
    Regular F where
  additive : ∀ x y z, B (x+y) z = B x z + B y z
  unit : ∀ w n, ‖θ w n‖ = 1
  shift : ∀ w, Automorphic B (θ w) (F w)
  affine : Affine θ

variable {F : Family d} {θ : Phases d}

lemma of_conditions (h : ∀ w, Conditions M B (θ w) (F w)) (ha : Affine θ) : Mixed B θ F :=
  ⟨⟨fun w => (h w).measurable,fun w => (h w).bounded⟩,
    (h ∅).add_left,fun w => (h w).norm_phase,fun w => (h w).shift,ha⟩

lemma Affine.forceOn (h : Affine θ) (k : Fin 3) :
    Affine (fun w => θ (insert k w)) := by
  intro w i j n hij
  dsimp only
  rw [Finset.insert_comm k i,Finset.insert_comm k j,Finset.insert_comm k i]
  exact h _ _ _ _ hij

lemma Affine.forceOff (h : Affine θ) (k : Fin 3) :
    Affine (fun w => θ (w.erase k)) := by
  intro w i j n hij
  dsimp only
  have he (w : Corner) : (insert k w).erase k = w.erase k := by
    ext l
    by_cases h : l = k <;> simp [h]
  by_cases hi : i = k
  · subst i
    rw [he,he]
  by_cases hj : j = k
  · subst j
    simp only [erase_insert_of_ne hi,he,mul_comm]
  simp only [erase_insert_of_ne hi,erase_insert_of_ne hj]
  exact h _ _ _ _ hij

lemma Mixed.insert (h : Mixed B θ F) (i : Fin 3) :
    Mixed B (fun w => θ (insert i w)) (fun w => F (insert i w)) :=
  ⟨⟨fun _ => h.meas _,fun _ => h.bounded _⟩,h.additive,fun _ => h.unit _,
    fun _ => h.shift _,h.affine.forceOn i⟩

lemma Mixed.erase (h : Mixed B θ F) (i : Fin 3) :
    Mixed B (fun w => θ (w.erase i)) (fun w => F (w.erase i)) :=
  ⟨⟨fun _ => h.meas _,fun _ => h.bounded _⟩,h.additive,fun _ => h.unit _,
    fun _ => h.shift _,h.affine.forceOff i⟩

#print axioms Mixed.insert
#print axioms Mixed.erase

end Cyclic.Sharp.Twist
end
