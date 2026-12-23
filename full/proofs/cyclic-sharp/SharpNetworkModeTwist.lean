import SharpNetworkModeDefs
import SharpDenomStraight

/-! The passive section is a degree-two twisted section. Its multiplier
is independent of the active base point, and its alternating form has
the orientation dictated by the dual action. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix ComplexConjugate Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

def subIncl : Pass G χ →ₗ[ℝ] kernel G χ :=
  (inclusion G χ U).codRestrict _ (in_kernel G χ U)

def bilinear (l : Label G) : LinearMap.BilinForm ℝ (Pass G χ) :=
  -(((Clinear G).compr₂ (pairing l)).compl₁₂ (inclusion G χ U) (inclusion G χ U)) -
    (2:ℝ)⁻¹ • ((AForm G χ).comp (subIncl G χ U) (subIncl G χ U))

lemma bilinear_apply (l : Label G) (x y : Pass G χ) :
    bilinear G χ U l x y = twistForm G χ U l x y := by
  change -pairing l (Clinear G (inclusion G χ U x) (inclusion G χ U y)) -
    (2:ℝ)⁻¹ * AForm G χ (subIncl G χ U x) (subIncl G χ U y) = _
  rw [AForm_apply,Clinear_apply,twistForm,div_eq_inv_mul]
  rfl

lemma matrix_dot (l : Label G) (n : PassZ G χ) (x : Pass G χ) :
    Twist.dot (twistMatrix G χ U l *ᵥ n) x =
      twistForm G χ U l x (Twist.castZ n) - twistForm G χ U l (Twist.castZ n) x := by
  let T := bilinear G χ U l - (bilinear G χ U l).flip
  have he (u v) : T u v = twistForm G χ U l u v - twistForm G χ U l v u := by
    change bilinear G χ U l u v - bilinear G χ U l v u = _
    rw [bilinear_apply,bilinear_apply]
  rw [← he]
  have hm (i) : ((twistMatrix G χ U l *ᵥ n) i:ℝ) = T (axis i 1) (Twist.castZ n) := by
    conv_rhs => rw [← unit_expansion (Twist.castZ n)]
    rw [Matrix.mulVec_apply,dotProduct,Int.cast_sum,map_sum]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul,Matrix.row_apply,twist_entry,skew_eq,map_smul,smul_eq_mul,he,mul_comm]
    rfl
  conv_rhs => rw [← unit_expansion x]
  rw [Twist.dot,map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [hm,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm]

lemma automorphic (f : G.Space → ℂ) (a : Act G χ) (l : Label G) :
    Twist.Automorphic (twistForm G χ U l) (twistPhase G χ U) (Fmode G f χ U a l) := by
  intro x n
  have hl : realZ (lattice G χ U n) ∈ kernel G χ := by
    rw [cast_lattice]
    exact in_kernel _ _ _ _
  have he := straight_shift G f χ (active G χ U a) l (inclusion G χ U x) (lattice G χ U n)
    (in_kernel _ _ _ _) hl
  rw [cast_lattice] at he
  simp only [Fmode,map_add,he,twistPhase,← Twist.phase_add]
  rw [twistForm,straightTwist]
  congr 2
  ring

variable {Y : Type} [TopologicalSpace Y] {a b : Y → Horiz G}

lemma continuous_C (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => C G (a x) (b x)) :=
  (part G 2).continuous_of_finiteDimensional.comp
    (G.continuous_mul.comp (((lift G 1).continuous_of_finiteDimensional.comp ha).prodMk
      ((lift G 1).continuous_of_finiteDimensional.comp hb)))

lemma continuous_H (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => H G χ (a x) (b x)) :=
  (pairing χ).continuous_of_finiteDimensional.comp
    ((part G 3).continuous_of_finiteDimensional.comp
    (G.continuous_mul.comp (((lift G 1).continuous_of_finiteDimensional.comp ha).prodMk
      ((lift G 1).continuous_of_finiteDimensional.comp hb))))

lemma continuous_q (ha : Continuous a) : Continuous (fun x => q G χ (a x)) :=
  ((continuous_H G χ ha ha).div_const _).add ((continuous_H G χ ha.neg ha.neg).div_const _)

lemma continuous_twist (l : Label G) : Continuous (Function.uncurry (twistForm G χ U l)) := by
  have ht := (inclusion G χ U).continuous_of_finiteDimensional
  have h₁ : Continuous (fun z : Pass G χ × Pass G χ => inclusion G χ U z.1) :=
    ht.comp continuous_fst
  have h₂ : Continuous (fun z : Pass G χ × Pass G χ => inclusion G χ U z.2) :=
    ht.comp continuous_snd
  exact ((pairing l).continuous_of_finiteDimensional.comp (continuous_C G h₁ h₂)).neg.sub
    (((continuous_H G χ h₁ h₂).sub (continuous_H G χ h₂ h₁)).div_const _)

variable {f : G.Space → ℂ}

lemma continuous_Fmode (hf : Continuous f) (u : Act G χ) (l : Label G) :
    Continuous (Fmode G f χ U u l) := by
  have ht := (inclusion G χ U).continuous_of_finiteDimensional
  have h₀ : Continuous (fun _ : Pass G χ => active G χ U u) := continuous_const
  have hh : Continuous (fun t => straightPhase G χ (active G χ U u) l (inclusion G χ U t)) :=
    (((pairing l).continuous_of_finiteDimensional.comp (continuous_C G h₀ ht)).add
      (continuous_H G χ h₀ ht)).add (continuous_q G χ ht)
  have he : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  exact (he.comp hh).mul ((continuous_mode G hf l χ).comp (h₀.add ht))

theorem conditions (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) (u : Act G χ) (l : Label G) :
    Twist.Conditions (twistMatrix G χ U l) (twistForm G χ U l) (twistPhase G χ U)
      (Fmode G f χ U u l) := by
  refine ⟨(continuous_twist _ _ _ _).measurable,?_,?_,matrix_dot G χ U l,
    fun _ => Twist.phase_norm _,(continuous_Fmode G χ U hf u l).measurable,
    ⟨1,?_⟩,automorphic G χ U f u l⟩
  · intro x y z
    simp only [← bilinear_apply,map_add,LinearMap.add_apply]
  · intro x y z
    simp only [← bilinear_apply,map_add]
  · intro x
    rw [Fmode_norm]
    exact mode_bound G hb _ _ _

#print axioms matrix_dot
#print axioms automorphic
#print axioms conditions

end Cyclic.Sharp.Vertical.Mode
end
