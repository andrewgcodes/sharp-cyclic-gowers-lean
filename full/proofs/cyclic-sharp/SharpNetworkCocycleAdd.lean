import SharpNetworkCocycleChar

/-! On differences of supported labels the symmetric cross-term from
the half quadratic correction is integral. Thus the phase is a character
of the period lattice on those differences, without choosing any roots. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d s : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} (l₀ : MidFreq G)

namespace Cocycle

lemma z_expansion (n : Z s) : ∑ j, n j • (Pi.single j 1 : Z s) = n := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

def linearize {X : Type} [AddCommGroup X] (ξ : Fin s → X) : Z s →+ X :=
  AddMonoidHom.mk' (fun n => ∑ j, n j • ξ j) (by
    intro a b
    simp only [Pi.add_apply,add_smul,sum_add_distrib])

lemma linearize_one {X : Type} [AddCommGroup X] (ξ : Fin s → X) (j : Fin s) :
    linearize ξ (Pi.single j 1) = ξ j := by
  change (∑ k, (Pi.single j 1 : Z s) k • ξ k) = _
  simp [Pi.single_apply,ite_smul]

lemma linearize_proj {X : Type} [AddCommGroup X] (ξ : Fin s → X) (g : X →+ Z s)
    (P : Matrix (Fin s) (Fin s) ℤ) (h : ∀ j, g (ξ j) = P *ᵥ Pi.single j 1) (n : Z s) :
    g (linearize ξ n) = P *ᵥ n := by
  change g (∑ j, n j • ξ j) = P.mulVecLin n
  conv_rhs => rw [← z_expansion n]
  rw [map_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul,map_zsmul,h]
  rfl

lemma agree (f g : Z s → ℂ) (hf : ∀ m n, f (m+n) = f m * f n)
    (hg : ∀ m n, g (m+n) = g m * g n) (hu : ∀ n, ‖f n‖ = 1)
    (h0 : f 0 = g 0) (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) (n : Z s) :
    f n = g n := by
  let A : AddSubgroup (Z s) := {
    carrier := {k | f k = g k}
    zero_mem' := h0
    add_mem' := by
      intro a b (ha : f a = g a) (hb : f b = g b)
      change f (a+b) = g (a+b)
      rw [hf,hg,ha,hb]
    neg_mem' := by
      intro a (ha : f a = g a)
      change f (-a) = g (-a)
      apply mul_right_cancel₀ (show f a ≠ 0 by intro he; simpa [he] using hu a)
      rw [← hf,neg_add_cancel,ha,← hg,neg_add_cancel,h0] }
  change n ∈ A
  rw [← z_expansion n]
  exact A.sum_mem fun j _ => A.zsmul_mem (h j : Pi.single j 1 ∈ A) _

variable (i : Primitive (count G 1) s)

lemma in_torus (z : Vec s) : i.re z ∈ realSpace i.K := by
  rw [← i.range_eq]
  exact LinearMap.mem_range_self _ _

lemma symmetric (hT : Radical G χ W (realSpace i.K)) {l : MidFreq G} (hl : rat l ∈ W)
    (a b : Vec s) :
    pairing l (C G (i.re a) (i.re b)) = pairing l (C G (i.re b) (i.re a)) := by
  have h := hT.vanish _ (in_torus G i b) _ hl (i.re a)
  rw [realQ_rat,B,dotProduct_sub,sub_eq_zero] at h
  exact h

lemma exponential_add (hT : Radical G χ W (realSpace i.K)) {x : Cover G} (hx : rat x.2 ∈ W)
    (m n : Z s) :
    Gowers.e (exponent G χ U l₀ (i.re (realZ (m+n))) x) =
      Gowers.e (exponent G χ U l₀ (i.re (realZ m)) x) *
        Gowers.e (exponent G χ U l₀ (i.re (realZ n)) x) := by
  have hm : integral (i.re (realZ m)) := by rw [i.cast]; exact integral_realZ _
  have hn : integral (i.re (realZ n)) := by rw [i.cast]; exact integral_realZ _
  obtain ⟨a,ha⟩ := pairing_whole x.2 (C_integral G hm hn)
  have hs := symmetric G χ i hT hx (realZ m) (realZ n)
  have he : exponent G χ U l₀ (i.re (realZ (m+n))) x =
      exponent G χ U l₀ (i.re (realZ m)) x + exponent G χ U l₀ (i.re (realZ n)) x +
        ((-a:ℤ):ℝ) := by
    have hmn : realZ (m+n) = realZ m + realZ n := Split.cast_add m n
    simp only [exponent_eq,hmn,map_add,C_add_left,C_add_right,Int.cast_neg]
    rw [← hs,ha]
    ring
  rw [he,Gowers.e_int,Twist.phase_add]

lemma scalar (τ : Z s →+ Ext.Dual (M G χ)) (n : Z s)
    (h : ∀ x : Cover G, rat x.2 ∈ W →
      Gowers.e (exponent G χ U l₀ (i.re (realZ n)) x) = Ext.char (τ n) (Ext.lift (M G χ) x)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : Cover G, coset G W l₀ x.2 →
      Gowers.e (exponent G χ U l₀ (i.re (realZ n)) x) = c * Ext.char (τ n) (Ext.lift (M G χ) x) := by
  let o : Cover G := (0,l₀)
  let z := i.re (realZ n)
  refine ⟨Gowers.e (exponent G χ U l₀ z o) * conj (Ext.char (τ n) (Ext.lift (M G χ) o)),
    by simp,?_⟩
  intro x hx
  have hE : exponent G χ U l₀ z x =
      exponent G χ U l₀ z o + exponent G χ U l₀ z (x-o) := by
    simp only [exponent,Prod.fst_sub,map_sub,LinearMap.sub_apply]
    ring
  change Gowers.e (exponent G χ U l₀ z x) = _
  rw [hE,Twist.phase_add,h (x-o) hx,map_sub,Ext.char_sub]
  ring

#print axioms exponential_add
#print axioms scalar
end Cocycle
end Cyclic.Sharp.Vertical
end
