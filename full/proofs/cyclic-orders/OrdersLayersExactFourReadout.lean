import OrdersLayersExactFourLabels
import OrdersLayersExactFourBlocks
import OrdersFibreNearFourDefs

/-! The earlier linear substitution gives an actual trilinear
readout on each guarded chart. Signs match the positive-base
second difference, with no contribution from the guard at a hit. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Gowers
open Sharp (eps)
open Control.Period (phase_norm)
open scoped ComplexConjugate
set_option autoImplicit false
variable {p m r n k M : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {small : Vec m → Prop}
    {Z : ZMod p → Vec m} (A : Charts n M γ χ Z small) (T : Tri m)

def readout (i : A.I) (x : ZMod p) : ℂ :=
  A.w i x * e (phase T (A.R (A.u i x)))

theorem guarded (i : A.I) : Guarded n (readout A T i) := by
  refine ⟨?_,A.d,A.size,A.u i,A.w i,pull T A.R,A.stable i,?_⟩
  · intro x
    rw [readout,norm_mul,phase_norm,mul_one]
    exact (A.stable i).2.2.1 x
  intro x
  rw [pull_diag,readout]

omit [NeZero p] in
theorem Guarded.mono {g : ZMod p → ℂ} (h : Guarded n g) (hle : n ≤ k) : Guarded k g := by
  obtain ⟨hb,d,hd,u,w,P,⟨hu,hn,hw,h⟩,hg⟩ := h
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle
  refine ⟨hb,d,hd.trans hle,u,w,P,⟨hu,fun x => (hn x).trans he,hw,?_⟩,hg⟩
  intro x y z hz
  obtain ⟨hxy,hz'⟩ := h x y z hz
  have hle' := mul_le_mul_of_nonneg_right he (norm_nonneg z)
  exact ⟨hxy.trans hle',hz'.imp_right (fun h' => h'.trans hle')⟩

theorem block_of_guarded (hc : CubicBlock) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [NeZero p], 2 ≤ n → ∀ {g : ZMod p → ℂ},
      Guarded (A*n) g → ∀ (a : ZMod p) (φ : ZMod p →+ ZMod p),
        Block (C*n^2) (C*n) (fun x => g (a+φ x)) := by
  obtain ⟨C,hC,h⟩ := hc A hA
  refine ⟨C,hC,?_⟩
  intro n p _ hn g hg a φ
  obtain ⟨_,d,hd,u,w,P,hs,he⟩ := hg
  simp only [he]
  exact h hn hd hs P a φ

def family (i : Labels A) : Fin 4 → ZMod p → ℂ :=
  ![readout A T i.1,readout A T i.2.1,readout A T i.2.2.1,readout A T i.2.2.2]

theorem family_guarded (i : Labels A) : ∀ j, Guarded n (family A T i j) := by
  intro j
  fin_cases j <;> exact guarded A T _

lemma signed_phase (u v w z : ℝ) :
    e u * conj (e v) * conj (e w) * e z = e (z-v-w+u) := by
  rw [← e_neg,← e_neg,← phase_sum,← phase_sum,← phase_sum]
  congr 1
  ring

def sheet (T : Tri m) (X a b : State m) :=
  phase T (X+a+b) - phase T (X+a) - phase T (X+b) + phase T X

theorem mixed_hits {s₁ s₂ : ZMod p} {h : ZMod p × ZMod p} {x : ZMod p} {i : Labels A}
    (hh : hits A s₁ s₂ h x i) :
    ‖mixed (family A T i) h x‖ = 1 ∧
    ∀ y, Bohr γ (eps n) y → Bohr χ (eps n) y →
      let l := fun j => center (γ j*y)
      mixed (family A T i) h (x+y) = mixed (family A T i) h x *
        e (increment T l (A.base x) (A.ray s₁ h.1) (A.ray s₂ h.2)) := by
  obtain ⟨⟨w₀,r₀,h₀⟩,⟨w₁,r₁,h₁⟩,⟨w₂,r₂,h₂⟩,⟨w₃,r₃,h₃⟩⟩ := hh
  let F := family A T i
  have hu (a : ZMod p) : mixed F h a =
      readout A T i.1 a * conj (readout A T i.2.1 (a+h.1)) *
      conj (readout A T i.2.2.1 (a+h.2)) * readout A T i.2.2.2 (a+h.1+h.2) := rfl
  have hx : mixed F h x = e (sheet T (A.base x) (A.ray s₁ h.1) (A.ray s₂ h.2)) := by
    rw [hu]
    simp only [readout,w₀,w₁,w₂,w₃,r₀,r₁,r₂,r₃,one_mul,signed_phase,sheet]
  refine ⟨by rw [show family A T i = F from rfl,hx,phase_norm],?_⟩
  intro y hy hy'
  obtain ⟨u₀,v₀⟩ := h₀ y hy hy'
  obtain ⟨u₁,v₁⟩ := h₁ y hy hy'
  obtain ⟨u₂,v₂⟩ := h₂ y hy hy'
  obtain ⟨u₃,v₃⟩ := h₃ y hy hy'
  rw [show family A T i = F from rfl,hx,hu,show x+y+h.1+h.2=x+h.1+h.2+y by abel,
    show x+y+h.1=x+h.1+y by abel,show x+y+h.2=x+h.2+y by abel]
  simp only [readout,u₀,u₁,u₂,u₃,v₀,v₁,v₂,v₃,one_mul,signed_phase,← phase_sum]
  congr 1
  unfold sheet increment change
  ring

#print axioms block_of_guarded
#print axioms mixed_hits
end Cyclic.Orders.NearFour.Exact.Cubic
end
