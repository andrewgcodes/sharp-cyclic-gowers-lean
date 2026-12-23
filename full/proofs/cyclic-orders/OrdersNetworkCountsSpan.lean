import OrdersBalanceDefs
import OrdersCoordExpPoly

/-! Polarization in every degree. Restrict a homogeneous power to a
line in the parameter space. Its values at nonnegative integers
determine its values on the real line, hence its differential at zero.
This strips off one affine factor at each induction step. -/

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sampling MeasureTheory Finset
open Sharp.Vertical (pairing)
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k p s : ℕ} {G : Model d}

namespace Lines

abbrev Param (s : ℕ) (R : Type) := R × (Fin s → R)

def atWord {R : Type} [AddCommGroup R] (v : Param s R) (w : Vertex s) := affine v.1 v.2 w
def real (v : Param s ℤ) : Vertex s → ℝ := fun w => ((atWord v w : ℤ) : ℝ)

lemma atWord_add {R : Type} [AddCommGroup R] (a b : Param s R) (w : Vertex s) :
    atWord (a+b) w = atWord a w + atWord b w := by
  simp only [atWord,affine,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib]
  abel

def line (a b : Param s ℤ) (n : ℤ) : Param s ℤ := a + n • b

lemma atWord_line (a b : Param s ℤ) (n : ℤ) (w : Vertex s) :
    atWord (line a b n) w = atWord a w + n * atWord b w := by
  rw [line,atWord_add]
  simp only [atWord,affine,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.mul_sum]

lemma split_word {a b : ℕ} (w : Vertex s) (hw : w.card ≤ a+b) :
    ∃ u : Terms s a, ∃ t : Terms s b, w = u.val ∪ t.val := by
  obtain ⟨u,hu,hc⟩ := Finset.exists_subset_card_eq (min_le_right a w.card)
  have ht : (w \ u).card ≤ b := by rw [card_sdiff_of_subset hu,hc]; omega
  exact ⟨⟨u,hc.trans_le (min_le_left _ _)⟩,⟨_,ht⟩,(union_sdiff_of_subset hu).symm⟩

lemma mono_product (u t : Vertex s) : mono (u ∪ t) = mono u * mono t := by
  funext w
  by_cases hu : u ⊆ w <;> by_cases ht : t ⊆ w <;> simp [mono,union_subset_iff,hu,ht]

lemma mono_first (t : Vertex s) (ht : t.card ≤ 1) : ∃ v : Param s ℤ, mono t = real v := by
  by_cases h : t = ∅
  · subst t
    refine ⟨(1,0),?_⟩
    funext w
    simp [mono,real,atWord,affine]
  obtain ⟨j,rfl⟩ := card_eq_one.mp (le_antisymm ht (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
  refine ⟨(0,Pi.single j 1),?_⟩
  funext w
  by_cases hj : j ∈ w <;> simp [mono,real,atWord,affine,Pi.single_apply,hj]

lemma linear_curve (F : (Vertex s → ℝ) →ₗ[ℝ] ℝ) (a b : Vertex s → ℝ) :
    realCurve.deg k (fun t => F ((a + t • b) ^ k)) := by
  have he (x : Vertex s → ℝ) : F x = ∑ w, F (Pi.single w 1) * x w := by
    have hx : x = ∑ w, x w • (Pi.single w 1 : Vertex s → ℝ) := by
      funext w
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [hx,map_sum]
    exact sum_congr rfl fun w _ => by rw [map_smul,smul_eq_mul,mul_comm]
  conv => arg 3; ext t; rw [he]
  apply realCurve.sum (f := fun w t => F (Pi.single w 1) * ((a+t • b)^k) w)
  intro w _
  apply realCurve.scale
  simp only [Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact realCurve.pow (realCurve.add (realCurve.const (a w))
    (realCurve.mul realCurve_id (realCurve.const (k := 0) (b w)))) _

lemma polarize (F : (Vertex s → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ v : Param s ℤ, F (real v ^ (k+1)) = 0) (a b : Param s ℤ) :
    F (real a ^ k * real b) = 0 := by
  let p := fun t : ℝ => real a + t • real b
  have hp : (fun t : ℝ => F (p t ^ (k+1))) = fun _ => 0 := by
    funext t
    refine realCurve_ext (linear_curve F (real a) (real b)) (realCurve.const (k := 0) 0) ?_ t
    intro n
    have he : real a + (n:ℝ) • real b = real (line a b n) := by
      funext w
      simp [real,atWord_line]
    rw [he,h]
  have hd : HasDerivAt (fun t => p t ^ (k+1)) (((k:ℝ)+1) • (real a ^ k * real b)) 0 := by
    apply hasDerivAt_pi.mpr
    intro w
    have h₁ : HasDerivAt (fun t : ℝ => p t w) (real b w) 0 := by
      simpa [p] using ((hasDerivAt_id' (0:ℝ)).mul_const (real b w)).const_add (real a w)
    simpa [p,mul_assoc] using! h₁.pow (k+1)
  let L : (Vertex s → ℝ) →L[ℝ] ℝ := ⟨F,F.continuous_of_finiteDimensional⟩
  have hd' : HasDerivAt (fun t : ℝ => F (p t ^ (k+1)))
      (F (((k:ℝ)+1) • (real a ^ k * real b))) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hp,map_smul,smul_eq_mul] at hd'
  exact (mul_eq_zero.mp (hd'.unique (hasDerivAt_const _ _))).resolve_left (by positivity)

lemma detects (F : (Vertex s → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ v : Param s ℤ, F (real v ^ k) = 0) (t : Vertex s) (ht : t.card ≤ k) :
    F (mono t) = 0 := by
  induction k generalizing F t with
  | zero =>
    have he : mono t = (1 : Vertex s → ℝ) := by
      have := Finset.card_eq_zero.mp (by omega : t.card = 0)
      funext w
      simp [mono,this]
    simpa only [he,pow_zero] using h 0
  | succ k ih =>
    obtain ⟨u,v,rfl⟩ := split_word t ht
    obtain ⟨b,hb⟩ := mono_first v.val v.property
    rw [mono_product,hb]
    exact ih (F.comp (LinearMap.mulRight ℝ (real b))) (fun a => polarize F h a b) _ u.property

#print axioms polarize
#print axioms detects
end Lines
end Cyclic.Orders.Nil.Balance
end
