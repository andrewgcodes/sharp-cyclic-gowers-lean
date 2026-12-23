import OrdersScaledPairRestrict
import OrdersCoefficientsNearFour

/-! Rescale only the real error coordinate. Multipliers
are never inverted in the target group. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Sharp
open Cube (pr pr_mono)
open NearFour.Metric (Close balls)
open NearFour.Slope (Quad alt4)
open NearFour (Vec)
open Coefficients (chain lines)
open Ordered (Idx Row)
open Response (Point)
open Response.Return.Anchored.Plan.Packet (point)
open Response.TripleSlope (turn companion on_line)
open Response.Refine (Chosen shadow)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p d n m v k l r b a : ℕ} [NeZero p]
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {D : Point (ZMod p) → Prop} {i : Fin 3} {f : ZMod p → ZMod p → G}
open Walks (Palette)
open NearFour (Lifts)
variable {A C : ℕ} {Z : Type} [AddCommGroup Z] [Module ℝ Z]

section
variable [NormedSpace ℝ E]

def dilate (π : E →+ G) (R : ℝ) : E →+ G :=
  AddMonoidHom.mk' (fun z => π (R • z)) (by intro x y;rw [smul_add,map_add])

lemma unit_of {R : ℝ} (hR : 0 < R) {x : G} (hx : Close π R x) :
    Close (dilate π R) 1 x := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨R⁻¹ • z,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by rwa [mul_one])
  change π (R • R⁻¹ • z) = π z
  rw [smul_inv_smul₀ hR.ne']

lemma restore {R S : ℝ} (hR : 0 ≤ R) {x : G} (hx : Close (dilate π R) S x) :
    Close π (R*S) x := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨R • z,?_,he⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left hz hR

#print axioms unit_of
#print axioms restore
end

/-! Two equal defect indices at a common total give the unit-radius quadruple count for the rescaled metric. -/
section
variable [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma from_palette {x : G} (hx : (rangeBalls π m).near n x) :
    Close π (2^(m+n)) x := by
  change Close π (↑((2:ℕ)^m*n)) x at hx
  apply hx.mono
  rw [pow_add]
  exact_mod_cast Nat.mul_le_mul_left ((2:ℕ)^m) (show n ≤ 2^n from Nat.lt_two_pow_self.le)

theorem quads {φ : ZMod p → G} (h : Palette n (rangeBalls π m) φ) (hn : 1 ≤ n) :
    eps (12*n) ≤ pr (NearFour.Metric.Good (dilate π (2^(m+n+1))) (fun _ => True) φ) := by
  obtain ⟨T,hT⟩ := h
  choose k hk using hT
  have hp : eps n ≤ pr (fun _ : ZMod p × Unit => True) :=
    (eps_le (Nat.zero_le _)).trans (by rw [Cube.pr_true];simp [eps])
  apply (Ordered.many_quads k (fun (_ : ZMod p) (_ : Unit) => True) hn hp).trans
  apply pr_mono
  rintro ⟨a,b,c⟩ hq
  let d := a+b-c
  have hd : c+d = a+b := by unfold d;abel
  have he : k a b = k c d := hq.1
  have h₁ := from_palette (hk a b)
  have h₂ := from_palette (hk c d)
  rw [he] at h₁
  rw [hd] at h₂
  refine ⟨⟨trivial,trivial,trivial,trivial⟩,unit_of (by positivity) ?_⟩
  rw [pow_succ,mul_two]
  convert h₁.add h₂.neg using 1
  change φ a+φ b-φ c-φ d = _
  abel

#print axioms quads
end

/-! A simultaneous affine approximation on a popular
subset. The size of the real cover of the exact coordinates is
unrestricted. -/
section
def Local (π : E →+ G) (cover : Z →+ G) (φ : ZMod p → G) (n m : ℕ) :=
  ∃ (S : ZMod p → Prop) (D r : ℕ) (Y : ZMod p → Vec r) (c : Z) (L : Vec r →ₗ[ℝ] Z),
    eps n ≤ pr S ∧ 1 ≤ D ∧ D ≤ 2^n ∧ Lifts n Y ∧
    ∀ x, S x → Close π (2^m) (D • φ x - cover (c + L (Y x)))

theorem chart (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
        {d m : ℕ}, d ≤ 2^(A*n) →
      ∀ (π : Vec d →+ G) (cover : Z →+ G), Function.Surjective cover →
      ∀ (φ : ZMod p → G), Palette n (rangeBalls π m) φ →
        Local π cover φ (C*n) ((m+n+1)+C*n) := by
  obtain ⟨C,hC,h⟩ := NearFour.Metric.mixed (A+12) (by omega)
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp G Z _ _ _ d m hd π cover hcover φ hφ
  have hx : A*n ≤ (A+12)*n := Nat.mul_le_mul_right _ (by omega)
  have hy : 12*n ≤ (A+12)*n := Nat.mul_le_mul_right _ (by omega)
  have he := (eps_le hy).trans (quads hφ (by omega))
  obtain ⟨S,D,r,Y,c,L,_,hs,hD,hD',hY,hg⟩ := hR hp
    (hd.trans (Nat.pow_le_pow_right (by decide) hx))
    (dilate π (2^(m+n+1))) (AddMonoidHom.id G) cover hcover _ φ he
  refine ⟨S,D,r,Y,c,L,hs,hD,hD',hY,?_⟩
  intro x hx
  rw [pow_add]
  exact restore (π:=π) (R:=(2:ℝ)^(m+n+1)) (by positivity) (hg x hx)

#print axioms chart
end

end Cyclic.Orders.Joint.ScaledPair
end
