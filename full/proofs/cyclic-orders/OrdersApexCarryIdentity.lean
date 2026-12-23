import OrdersUnitsOrbitDefs
import OrdersApexCarryDefs
import CoordLift

/-! The full translation module has many top coordinates. On the
coherent lift all their unwanted contributions are Boolean polynomials
of degree below k. Apply the moment identity before changing the
argument of the distinguished binomial monomial. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Carry
open Nil Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k D d e : ℕ} {G : Model d} {Q : Bin.Index G}

lemma alt_real (f : Word k → ℝ) :
    alt f = ∑ t, (-1:ℝ)^t.card * f t := by
  simp only [alt,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

lemma to_low {f : Word k → ℝ} (h : BoolPoly e f) : low (e+1) f := by
  induction h with
  | term s hs r =>
    refine ⟨fun u => if u=s then r else 0,?_,?_⟩
    · intro u hu
      exact if_neg (by intro hh; subst u; omega)
    intro t
    simp [Nil.mono,mul_ite]
  | add _ _ ih il =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := il
    exact ⟨fun t => c t + b t,fun t ht => by simp only [hc _ ht,hb _ ht,add_zero],
      fun t => by rw [sum_add_distrib,← he,← hf]⟩

lemma vanish {f : Word k → ℝ} (h : BoolPoly D f) (hk : D < k) : alt f = 0 := by
  have hz := h.alternating hk
  simp only [pow_add,mul_assoc,← mul_sum] at hz
  rw [alt_real]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

lemma on_cube {g : Word k → Vec d} (hg : G.Cube g)
    {F : Vec d → ℝ} (hF : Bin.Form G e F) : BoolPoly e (fun t => F (g t)) := by
  induction hF with
  | const r => exact Coord.BoolPoly.const _
  | add _ _ ih ig => exact ih.add ig
  | var i _ ih => exact (hg.boolPoly i).mul ih
  | mono h _ ih => exact ih.weak h

def residual (G : Model d) (i : Bin.Index G) (g r : Vec d) :=
  Bin.mon i.val g - (if Bin.grade G i = G.step then Bin.mon i.val r else 0)

def clean (G : Model d) (V : Quant.Coeff G) (g : Vec d) :=
  Quant.read G V 0 -
    ∑ i : Bin.Index G, if Bin.grade G i = G.step then V i * Bin.mon i.val g else 0

lemma clean_poly {V : Word k → Quant.Coeff G} {g : Word k → Vec d}
    (hD : G.step ≤ D) (hg : G.Cube g)
    (hv : ∀ i, BoolPoly (D-Bin.grade G i) (fun t => V t i)) :
    BoolPoly D (fun t => clean G (V t) (g t)) := by
  unfold clean Quant.read
  apply (Coord.BoolPoly.grading k).sub
  · apply (Coord.BoolPoly.grading k).sum
    intro i _
    have h := (hv i).weak (Nat.sub_le D _)
    simpa only [mul_comm (Bin.mon i.val 0)] using! h.scale (Bin.mon i.val 0)
  apply (Coord.BoolPoly.grading k).sum
  intro i _
  by_cases hi : Bin.grade G i = G.step
  · simp only [hi,if_true]
    have hp := (hv i).mul (on_cube hg (Bin.Form.monomial G i.val))
    exact hp.weak (le_of_eq (Nat.sub_add_cancel (i.property.trans hD)))
  simp only [if_neg hi]
  exact Coord.BoolPoly.const _

def trim (G : Model d) (n : Bin.Index G → ℤ) (i : Bin.Index G) :=
  if Bin.grade G i = G.step then 0 else n i

lemma point {V W : Quant.Coeff G} {g r : Vec d} {v : ℝ}
    (hQ : Bin.grade G Q = G.step) (n : Bin.Index G → ℤ)
    (hn : ∀ i, W i = n i)
    (ht : ∀ i, Bin.grade G i = G.step → V i + W i = if i=Q then v else 0) :
    Quant.read G V 0 + Quant.read G W g =
      clean G V g + v * Bin.mon Q.val g +
        ∑ i, (trim G n i : ℝ) * residual G i g r := by
  have h (i : Bin.Index G) :
      W i * Bin.mon i.val g =
        -(if Bin.grade G i = G.step then V i * Bin.mon i.val g else 0) +
        (if i=Q then v * Bin.mon Q.val g else 0) +
        (trim G n i : ℝ) * residual G i g r := by
    by_cases hi : Bin.grade G i = G.step
    · have htop := ht i hi
      simp only [trim,hi,if_true,Int.cast_zero,zero_mul,add_zero]
      by_cases h : i = Q
      · subst i
        rw [if_pos rfl] at htop ⊢
        rw [← htop]
        ring
      rw [if_neg h] at htop ⊢
      rw [show W i = -V i by linarith]
      ring
    have hne : i ≠ Q := fun h => hi (h ▸ hQ)
    simp only [if_neg hi,if_neg hne,trim,residual,hn,neg_zero,zero_add,sub_zero]
  have hsum : Quant.read G W g = _ := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [hsum,sum_add_distrib,sum_add_distrib,sum_neg_distrib,sum_ite_eq',if_pos (mem_univ Q)]
  unfold clean
  ring

lemma cube_identity {V W : Word k → Quant.Coeff G} {g r : Word k → Vec d}
    (hD : G.step ≤ D) (hk : D < k) (hQ : Bin.grade G Q = G.step)
    (hg : G.Cube g) (hv : ∀ i, BoolPoly (D-Bin.grade G i) (fun t => V t i))
    (n : Word k → Bin.Index G → ℤ) (hn : ∀ t i, W t i = n t i)
    (v : Word k → ℝ) (w : Word k → ℤ)
    (ht : ∀ t i, Bin.grade G i = G.step → V t i + W t i = if i=Q then v t else 0)
    (hs : ∀ R : Word k → ℝ, low (G.step+1) R →
      (∑ t, (w t:ℝ) * R t) = alt (fun t => v t * R t)) :
    (∑ t, (w t:ℝ) * Bin.mon Q.val (r t)) -
        alt (fun t => Quant.read G (V t) 0 + Quant.read G (W t) (g t)) =
      ∑ t, (-(w t:ℝ) * residual G Q (g t) (r t) -
        (-1:ℝ)^t.card * ∑ i, (trim G (n t) i:ℝ) * residual G i (g t) (r t)) := by
  have hq := hs (fun t => Bin.mon Q.val (g t))
    (to_low ((on_cube hg (Bin.Form.monomial G Q.val)).weak hQ.le))
  have hz := vanish (clean_poly hD hg hv) hk
  rw [alt_real] at hz hq ⊢
  simp only [fun t => point (g := g t) (r := r t) hQ (n t) (hn t) (ht t),
    mul_add,sum_add_distrib,hz,zero_add,← hq]
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [residual,if_pos hQ]
  ring

#print axioms cube_identity
end Cyclic.Orders.Agreement.Carry
end
