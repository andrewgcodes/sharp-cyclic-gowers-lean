import OrdersPinCover
import Mathlib.Tactic.FinCases

/-! The centre relation refers to absolute overlap of phases.
The conclusion uses the ratio at the original point and the fixed
centre. The intermediate vertices can depend on that point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X G V : Type} [Fintype X] [AddCommGroup G]

def adjacent (x : X → G) (p κ ε : ℝ) (F : V → X → ℂ) (v w : V) :=
  (∀ a, ‖F v a‖ = 1) ∧ (∀ a, ‖F w a‖ = 1) ∧
  Matched x (ratio (F v) (F w)) ε ∧ p*κ ≤ ‖∑ a, ratio (F v) (F w) a‖

theorem adjacent.symm {x : X → G} {p κ ε : ℝ} {F : V → X → ℂ} {v w}
    (h : adjacent x p κ ε F v w) : adjacent x p κ ε F w v := by
  have he (a) : ratio (F w) (F v) a = conj (ratio (F v) (F w) a) := by
    simp [ratio,mul_comm]
  refine ⟨h.2.1,h.1,?_,?_⟩
  · intro a b c d e
    have ha (s t) : ratio (F w) (F v) s * conj (ratio (F w) (F v) t) =
        conj (ratio (F v) (F w) s * conj (ratio (F v) (F w) t)) := by rw [he,he,map_mul]
    rw [ha,ha,← map_sub,Complex.norm_conj]
    exact h.2.2.1 _ _ _ _ e
  simp_rw [he]
  rw [← map_sum,Complex.norm_conj]
  exact h.2.2.2

omit [Fintype X] in
lemma collapse (A B C : X → ℂ) (hB : ∀ a, ‖B a‖ = 1) (a : X) :
    ratio A B a * ratio B C a = ratio A C a := by
  have h : B a * conj (B a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hB];simp
  unfold ratio
  calc
    _ = A a * conj (C a) * (B a * conj (B a)) := by ring
    _ = _ := by rw [h,mul_one]

theorem five_gain {x : X → G} {p D ε κ : ℝ} (hx : Function.Injective x)
    (hp : 0 < p) (hD : 0 < D) (hc : Fintype.card X ≤ p)
    (hd : (letters x).card ≤ D*p) (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    {F : V → X → ℂ} {s t : V} (h : Degrees.five (adjacent x p κ ε F) s t) :
    κ^10 / D^4 - 4*ε ≤ score x p 4 (ratio (F t) (F s)) := by
  obtain ⟨a,⟨b,⟨c,hbc,hsc⟩,⟨d,hbd,had⟩⟩,hat⟩ := h
  let g := ![ratio (F a) (F d),ratio (F d) (F b),ratio (F b) (F c),ratio (F c) (F s)]
  have hg (i : Fin 4) : Gowers.Bdd (g i) ∧ Matched x (g i) ε ∧ p*κ ≤ ‖∑ u, g i u‖ := by
    have H {u v} (e : adjacent x p κ ε F u v) :
        Gowers.Bdd (ratio (F u) (F v)) ∧ Matched x (ratio (F u) (F v)) ε ∧
          p*κ ≤ ‖∑ t, ratio (F u) (F v) t‖ :=
      ⟨ratio_bdd (fun _ => (e.1 _).le) (fun _ => (e.2.1 _).le),e.2.2⟩
    fin_cases i
    · exact H had
    · exact H hbd.symm
    · exact H hbc
    · exact H hsc.symm
  have hb := chain hx hp hD hc hd hε hκ (ratio (F t) (F a)) g
    (ratio_bdd (fun _ => (hat.2.1 _).le) (fun _ => (hat.1 _).le))
    (fun i => (hg i).1) (fun i => (hg i).2.1) hat.symm.2.2.2 (fun i => (hg i).2.2)
  have eq : (fun u => ratio (F t) (F a) u * ∏ i, g i u) = ratio (F t) (F s) := by
    funext u
    simp only [g,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.prod_univ_zero,mul_one,← mul_assoc]
    rw [collapse _ _ _ hat.1,collapse _ _ _ had.2.1,collapse _ _ _ hbc.1,
      collapse _ _ _ hsc.2.1]
  rw [eq] at hb
  norm_num at hb
  exact sub_le_iff_le_add.mpr hb

#print axioms five_gain
end Cyclic.Orders.Joint.Pin
end
