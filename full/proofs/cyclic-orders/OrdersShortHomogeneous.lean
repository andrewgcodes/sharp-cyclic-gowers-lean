import OrdersBalanceDefs

/-! Homogeneous part of a weighted correction. The auxiliary family
at parameter t is obtained by rescaling inputs by reciprocal dilations.
It extends continuously to zero, and the remainder still has rational
coefficients with strictly smaller weighted degree. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}

def dil (G : Model d) (t : ℝ) (x : Vec d) : Vec d := fun i => t^(G.w i) * x i

lemma dil_cancel (G : Model d) {t : ℝ} (ht : t ≠ 0) (x : Vec d) :
    dil G t⁻¹ (dil G t x) = x := by
  funext i
  rw [dil,dil,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ht)]

lemma dil_axis (G : Model d) (t : ℝ) (i : Fin d) (s : ℝ) :
    dil G t (axis i s) = axis i (t^(G.w i) * s) := by
  funext j
  by_cases he : j = i <;> simp [he,dil,axis]

structure Scaling (G : Model d) (n : ℕ) (f : Vec d → Vec d → ℝ)
    (u : ℝ → Vec d → Vec d → ℝ) : Prop where
  cont : Continuous (fun p : ℝ × Vec d × Vec d => u p.1 p.2.1 p.2.2)
  eval : ∀ t : ℝ, t ≠ 0 → ∀ x y, u t x y = t^n * f (dil G t⁻¹ x) (dil G t⁻¹ y)
  top : Cross G.w n (u 0)
  rem : Cross G.w (n-1) (fun x y => f x y - u 0 x y)
  hom : ∀ t x y, u 0 (dil G t x) (dil G t y) = t^n * u 0 x y

variable {f : Vec d → Vec d → ℝ} {u : ℝ → Vec d → Vec d → ℝ}

lemma Scaling.left (hu : Scaling G n f u) (i : Fin d) :
    Scaling G (G.w i+n) (fun x y => x i * f x y) (fun t x y => x i * u t x y) := by
  refine ⟨((continuous_apply i).comp continuous_snd.fst).mul hu.cont,?_,.left i hu.top,?_,?_⟩
  · intro t ht x y
    simp only [hu.eval t ht,pow_add,dil,inv_pow]
    field_simp
  · simp only [← mul_sub]
    by_cases hn : n = 0
    · have hz (x y) : f x y - u 0 x y = 0 := G.cross_vanish hu.rem
        (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero]
      exact .zero
    exact .mono (by omega : G.w i + (n-1) ≤ G.w i+n-1) (.left i hu.rem)
  · intro t x y
    simp only [hu.hom,pow_add,dil]
    ring

lemma Scaling.right (hu : Scaling G n f u) (i : Fin d) :
    Scaling G (G.w i+n) (fun x y => y i * f x y) (fun t x y => y i * u t x y) := by
  refine ⟨((continuous_apply i).comp continuous_snd.snd).mul hu.cont,?_,.right i hu.top,?_,?_⟩
  · intro t ht x y
    simp only [hu.eval t ht,pow_add,dil,inv_pow]
    field_simp
  · simp only [← mul_sub]
    by_cases hn : n = 0
    · have hz (x y) : f x y - u 0 x y = 0 := G.cross_vanish hu.rem
        (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero]
      exact .zero
    exact .mono (by omega : G.w i + (n-1) ≤ G.w i+n-1) (.right i hu.rem)
  · intro t x y
    simp only [hu.hom,pow_add,dil]
    ring

lemma Scaling.raise (hu : Scaling G n f u) (hf : Cross G.w n f) {m : ℕ} (h : n < m) :
    Scaling G m f (fun t x y => t^(m-n) * u t x y) := by
  have hv : (0:ℝ)^(m-n) = 0 := zero_pow (by omega)
  refine ⟨(continuous_fst.pow _).mul hu.cont,?_,?_,?_,?_⟩
  · intro t ht x y
    rw [hu.eval t ht,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
  · simp only [hv,zero_mul]
    exact .zero
  · simp only [hv,zero_mul,sub_zero]
    exact .mono (by omega) hf
  · simp only [hv,zero_mul,mul_zero,implies_true]

theorem exists_scaling (h : Cross G.w n f) : ∃ u, Scaling G n f u := by
  induction h with
  | zero =>
    exact ⟨fun _ _ _ => 0,continuous_const,fun _ _ _ _ => (mul_zero _).symm,.zero,
      by simp only [sub_self];exact .zero,fun _ _ _ => (mul_zero _).symm⟩
  | pair i j =>
    refine ⟨fun _ x y => x i * y j,by fun_prop,?_,.pair _ _,?_,?_⟩
    · intro t ht x y
      simp only [dil,pow_add,inv_pow]
      field_simp
    · simp only [sub_self]
      exact .zero
    · intro t x y
      simp only [pow_add,dil]
      ring
  | left i _ ih => obtain ⟨u,hu⟩ := ih; exact ⟨_,hu.left i⟩
  | right i _ ih => obtain ⟨u,hu⟩ := ih; exact ⟨_,hu.right i⟩
  | scale q _ ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨fun t x y => q * u t x y,continuous_const.mul hu.cont,?_,.scale _ hu.top,?_,?_⟩
    · intro t ht x y
      rw [hu.eval t ht,mul_left_comm]
    · simp only [← mul_sub]
      exact .scale q hu.rem
    · intro t x y
      rw [hu.hom,mul_left_comm]
  | add _ _ ih ig =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ig
    refine ⟨fun t x y => u t x y + v t x y,hu.cont.add hv.cont,?_,hu.top.add hv.top,?_,?_⟩
    · intro t ht x y
      rw [hu.eval t ht,hv.eval t ht,mul_add]
    · convert hu.rem.add hv.rem using 1
      funext x y
      ring
    · intro t x y
      rw [hu.hom,hv.hom,mul_add]
  | mono h hf ih =>
    obtain ⟨u,hu⟩ := ih
    rcases h.eq_or_lt with rfl|h
    · exact ⟨u,hu⟩
    exact ⟨_,hu.raise hf h⟩

#print axioms exists_scaling
end Cyclic.Orders.Nil.Balance
end
