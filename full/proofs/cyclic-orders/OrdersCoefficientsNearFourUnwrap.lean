import OrdersCoefficientsNearFourSamples

/-! A single lift on the entire high spectrum. On matched pairs the
unwrapped relation is an equality of real functions, including the
linear term of the original error representative. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module Balls
open Sharp (eps)
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {E G I Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup G]
  [Fintype I] {p : ℕ} [NeZero p] {L t j : ℕ}
  {π : E →+ G} {X : I → ZMod p × G} {θ : Y → E} {χ : Y → G →+ UnitAddCircle}

def metric (π : E →+ G) (p : ℕ) [NeZero p] : Balls (ZMod p × G) :=
  ((balls π).graph (ZMod p)).scaled 16

def paired (π : E →+ G) (X : I → ZMod p × G) (a b c d : I) :=
  (X a).1 - (X b).1 = (X c).1 - (X d).1 ∧
    Close π 16 ((X a).2 - (X b).2 - ((X c).2 - (X d).2))

def linear (θ : Y → E) : E →ₗ[ℝ] (Y → ℝ) :=
  LinearMap.pi fun i => (innerSL ℝ (θ i)).toLinearMap

lemma legal (hc : ∀ a z, χ a (π z) = quotient (inner ℝ (θ a) z))
    (a b : Y) (z : E) :
    (χ a-χ b) (π z) = quotient (inner ℝ (θ a-θ b) z) := by
  rw [AddMonoidHom.sub_apply,hc,hc,inner_sub_left,map_sub]

lemma control_turn (hc : ∀ a z, χ a (π z) = quotient (inner ℝ (θ a) z))
    (hh : ∀ a b z, ‖z‖ ≤ 16*(2:ℝ)^L → |inner ℝ (θ a-θ b) z| ≤ 1/8000)
    {g : G} (ht : t ≤ 2^L) (h : Close π ((16*t:ℕ):ℝ) g) (a b : Y) :
    ‖turn ((χ a-χ b) g) - 1‖ ≤ 1/1000 := by
  obtain ⟨z,hz,rfl⟩ := h
  rw [legal hc,turn_real]
  apply (Denom.Scalar.chord_upper _).trans
  have he : ((16*t:ℕ):ℝ) ≤ 16*(2:ℝ)^L := by exact_mod_cast Nat.mul_le_mul_left 16 ht
  linarith only [hh a b z (hz.trans he)]

lemma control_joint (hc : ∀ a z, χ a (π z) = quotient (inner ℝ (θ a) z))
    (hh : ∀ a b z, ‖z‖ ≤ 16*(2:ℝ)^L → |inner ℝ (θ a-θ b) z| ≤ 1/8000)
    (ht : t ≤ 2^L) (a b : Y) (u : ZMod p) (g : ZMod p × G) (h : (metric π p).near t g) :
    ‖turn (joint u (χ a-χ b) g) - 1‖ ≤ 1/1000 := by
  have he : g.1 = 0 := h.1
  rw [joint_eq,he,Gowers.chi_zero,one_mul]
  exact control_turn hc hh ht h.2 a b

omit [Fintype I] in
lemma lift_identity {a b c d : I} {v : I → ℝ} {z : E} (u : ZMod p)
    (χ : G →+ UnitAddCircle) (y : E) (x₀ : ZMod p × G)
    (hv : ∀ i, |v i| ≤ 1/100 ∧ quotient (v i) = joint u χ (X i - x₀))
    (horiz : (X a).1-(X b).1 = (X c).1-(X d).1)
    (vert : π z = (X a).2-(X b).2-((X c).2-(X d).2))
    (hc : χ (π z) = quotient (inner ℝ y z)) (hy : |inner ℝ y z| ≤ 1/8000) :
    v a - v b - (v c - v d) = inner ℝ y z := by
  refine residue_unique ?_ ?_
  · rw [map_sub,map_sub,map_sub,(hv _).2,(hv _).2,(hv _).2,(hv _).2,
      ← map_sub,← map_sub,← map_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    have he : X a-X b-(X c-X d) = (0,π z) :=
      Prod.ext (sub_eq_zero.mpr horiz) vert.symm
    rw [he,joint,AddMonoidHom.mk'_apply,mul_zero,map_zero,zero_add,hc]
  · have ha := abs_le.mp (hv a).1
    have hb := abs_le.mp (hv b).1
    have hcc := abs_le.mp (hv c).1
    have hd := abs_le.mp (hv d).1
    rw [abs_lt]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hcc.1,hcc.2,hd.1,hd.2,
      (abs_le.mp hy).1,(abs_le.mp hy).2]

theorem unwrap_band (hc : ∀ a z, χ a (π z) = quotient (inner ℝ (θ a) z))
    (hh : ∀ a b z, ‖z‖ ≤ 16*(2:ℝ)^L → |inner ℝ (θ a-θ b) z| ≤ 1/8000)
    (ht : t ≤ 2^L) (μ : Law I) (S : I → Prop) (hS : ∃ i, S i)
    (hm : ∀ a b, S a → S b → (metric π p).moves (powerLaw μ j) (walk X j)
      (X a-X b) t (1/1000000)) (b : Y) (D : Y → Prop)
    (hs : ∀ a, D a → loud μ X j (χ a - χ b)) :
    ∃ v : Subtype S → Subtype D → ℝ, (∀ i y, |v i y| ≤ 1/100) ∧
      ∀ a b' c d : Subtype S, paired π X a b' c d →
      ∃ z : E, ‖z‖ ≤ 16 ∧ π z = (X a).2-(X b').2-((X c).2-(X d).2) ∧
        v a-v b'-(v c-v d) = linear (fun y : Subtype D => θ y-θ b) z := by
  obtain ⟨i₀,h₀⟩ := hS
  choose u hu using fun a : Subtype D => hs a a.property
  choose v hv he using fun (i : Subtype S) (a : Subtype D) =>
    Transfer.centered (hm i i₀ i.property h₀) _ (control_joint hc hh ht a b (u a)) (hu a)
  refine ⟨v,hv,?_⟩
  rintro a b' c d ⟨h, z,hz,hπ⟩
  refine ⟨z,hz,hπ,?_⟩
  funext i
  exact lift_identity (X := fun i : Subtype S => X i) (v := fun x => v x i)
    (a := a) (b := b') (c := c) (d := d) (u i) _ _ (X i₀) (fun x => ⟨hv x i,he x i⟩)
    h hπ (legal hc i b z) (hh _ _ _
      (hz.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))))

#print axioms unwrap_band
end Cyclic.Orders.NearFour.Metric
end
