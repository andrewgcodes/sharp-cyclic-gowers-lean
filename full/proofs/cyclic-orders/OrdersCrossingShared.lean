import OrdersCrossingCutoff

/-! A shared realization supplies the measured public
entries on each translated diagonal. The comparison uses
that very orbit with the same step, dimension and period. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
variable {p r m J D n b : ℕ} {I : Type}
variable {P : X p (r+2) → I → ℂ} {s : History p} {g : X p (r+2) → ℂ}


variable [Fact (Nat.Prime p)]

def Shared (P : X p (r+2) → I → ℂ) (s : History p) (m J D n : ℕ) : Prop :=
  ∀ (a : X p (r+2)) (b : ZMod p) {N : ℕ} [NeZero N] (t : ZMod N) (q : Fin (copies N p)),
    ∃ e ≤ D, ∃ G : Nil.Model e, G.step = r+2 ∧ G.Realized ∧
      ∃ u, G.Linear N u ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (G.pow u i)) ∧
      ∀ x y : ZMod N,
        |cutoff (x-t) - cutoff (y-t)| ≤ (2:ℝ)^n * G.dist (G.orbit u x) (G.orbit u y) ∧
        pullCalls s m J (fun v w => ∀ i, |cutoff (x-t)| * ‖P v i - P w i‖ ≤
          (2:ℝ)^n * G.dist (G.orbit u x) (G.orbit u y))
          (fun i => a i + (commonSlope (r+2)*blockIndex p t q.val x+b))
          (fun i => a i + (commonSlope (r+2)*blockIndex p t q.val y+b))

theorem Shared.observes (h : Shared P s m J D n) (hg : Bdd g)
    (hc : Controls P s m J b g) : Observes D (b+n) g := by
  refine ⟨hg,?_⟩
  intro a z N _ t q
  obtain ⟨e,he,G,hk,hG,u,hu,hi,hL⟩ := h a z t q
  refine ⟨e,he,G,hk,hG,u,hu,hi,?_⟩
  intro x y
  obtain ⟨hf,hv⟩ := hL x y
  have hd := G.dist_nonneg (G.orbit u x) (G.orbit u y)
  refine ⟨hf.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left n b)) hd),?_⟩
  rw [pow_add,mul_assoc]
  exact hc.weighted (abs_nonneg _) (mul_nonneg (by positivity) hd) hv

theorem Shared.conjugate (h : Shared P s m J D n) (hg : Bdd g)
    (hc : Controls P s m J b g) : Observes D (b+n) (fun v => conj (g v)) := by
  have ho := h.observes hg hc
  exact ⟨fun v => by rw [Complex.norm_conj]; exact hg v,
    fun a z => Block.conj (g:=fun x => g (fun i => a i + (commonSlope (r+2)*x+z)))
      (ho.2 a z)⟩

#print axioms Shared.observes
#print axioms Shared.conjugate

end Cyclic.Orders.Joint.Crossing
end
