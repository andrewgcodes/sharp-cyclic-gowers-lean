import OrdersControlMultiLift
import OrdersControlMultiRound
import OrdersControlMultiFlow

/-! Lifting and stretching the orbit at a section. Evaluation of the
reduced polynomial and of the ordered jet respects all weights. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

variable {M N : ℕ} [NeZero N] {T : Model m}

def sectionAt (N : ℕ) [NeZero N] (v : Fin b → ZMod M) (x : Fin b → ZMod N) :=
  fun i => (↑(x i).val : ZMod M) + v i

lemma stretch (N : ℕ) [NeZero N] (v : Fin b → ZMod M)
    {g : (Fin b → ZMod M) → Vec d} (hg : G.Polynomial g) :
    ∃ p, Reg G p ∧ ∀ x, G.EquivMod (p (frac x)) (g (sectionAt N v x)) := by
  obtain ⟨q,hq,he⟩ := modular (hg.comp_add (AddMonoidHom.id _) v)
  refine ⟨fun t => q ((N:ℝ) • t),fun i =>
    sub_poly (poly b) (p := fun t => (N:ℝ) • t) (fun j => (poly b).scale _ (coord j))
      (hq i),fun x => ?_⟩
  let z : I b := fun i => (x i).val
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h₁ : (N:ℝ) • frac x = atZ z := by
    ext i
    simp only [frac,Pi.smul_apply,smul_eq_mul,atZ,z,Int.cast_natCast]
    field_simp
  have h₂ : sectionAt N v x = v + AddMonoidHom.id _ (fun i => (z i : ZMod M)) := by
    ext i; simp [z,sectionAt,add_comm]
  dsimp only
  rw [h₁,h₂]
  exact he z

namespace Tower
variable (U : Tower G b T)
def read (q : Vec b → Vec d) (y : Vec m) := G.mul (q (U.time y)) (U.ev y 0)

lemma read_form {q : Vec b → Vec d} (hq : Reg G q) (i : Fin d) :
    Bin.Form T (G.w i) (fun y => U.read q y i) := by
  have ht : ∀ j, Bin.Form T 1 (fun y => U.time y j) := by
    intro j
    obtain ⟨l,hl,h⟩ := U.clock_coord j
    simp only [h]
    exact hl ▸ (Bin.Form.variable_at T l)
  exact PolynomialOps.prod (graded T) (G := G) (p := fun y => q (U.time y))
    (q := fun y => U.ev y 0) (fun j => sub_poly _ (p := U.time) ht (hq j)) U.form i

theorem section_read (N : ℕ) [NeZero N] (v : Fin b → ZMod M)
    {g : (Fin b → ZMod M) → Vec d} (hg : G.Polynomial g) :
    ∃ (y : (Fin b → ZMod N) → Vec m) (q : Vec b → Vec d), T.Polynomial y ∧
      (∀ x, ‖y x‖ ≤ 1) ∧ Reg G q ∧ (∀ x, ‖q (U.time (y x))‖ ≤ size b G.step) ∧
      ∀ x, G.EquivMod (U.read q (y x)) (g (sectionAt N v x)) := by
  obtain ⟨p,hp,he⟩ := stretch N v hg
  obtain ⟨q,γ,hq,hγ,hi,hb,hm⟩ := hp.reduce
  obtain ⟨y,hy,hy',ht,hv⟩ := U.realize N hγ hi
  refine ⟨y,q,hy,hy',hq,fun x => ?_,fun x => ?_⟩
  · rw [ht]
    exact hb _ (frac_box x).norm_le
  rw [read,ht]
  have h := (hv x).mul_left (q (frac x))
  rw [hm] at h
  exact h.trans (he x)

#print axioms section_read
end Tower
end Cyclic.Orders.Agreement.Multi
end
