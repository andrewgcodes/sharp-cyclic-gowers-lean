import OrdersRectFlagMass
import OrdersOrderedFlag

/-! A single patch pattern and predictor work on all retained tuples.
Both predictions and coherence use the given corrected steps. -/
noncomputable section
namespace Cyclic.Orders.Flag.Coherence
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps Z)
open scoped Classical
set_option autoImplicit false

def Prepared (r a K : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ, ∀ {p m : ℕ} [Fact (Nat.Prime p)], R ≤ p →
  ∀ {U : Fin m → ZMod p} {Z₀ : ZMod p → Vec m} {y : X p r → Fin r → Vec m}
    {P : Form r m} {L : X p r → Vec m →ₗ[ℝ] ℝ} {E : X p r → Prop},
    Ordinary n U Z₀ y P L E →
    ∃ (u : ZMod p → Z m) (k : ℕ) (γ : Fin k → ZMod p) (V : Finset (Z m))
      (ρ : ZMod p → Z m → ℝ) (w : ZMod p → ℝ) (H : Finset (Z m))
      (j : Word r → ZMod p → ℝ) (F : X p r → Prop),
      Predictor (a*n) u γ V ρ w H ∧ (∀ i, Patch U ((2:ℝ)^(a*n)) (j i)) ∧
      (∀ h, F h → E h) ∧ eps (a*n) ≤ Cube.pr F ∧
      (∀ x i, (u x i:ℝ) = Z₀ x i - centered U x i) ∧
      (∀ b : Aux (4*2^(a*n)+1) m r, ∀ i, Observation (r+1) K (K*(a*n)^r) (K*(a*n))
        (masks U P j V ρ b i)) ∧
      ∀ h, F h → eps (a*n) ≤ Cube.pr (pass j h) ∧ Hit (a*n) U Z₀ h (y h) V ρ ∧
        ∃ D : Word r → Z m, D ∅ = 0 ∧ (∀ i b, (D i b).natAbs ≤ 2^(a*n)) ∧
        Aligned U j h (y h) D

theorem prepare (r : ℕ) (hobs : Masked r) :
    ∃ a K, 1 ≤ a ∧ 1 ≤ K ∧ Prepared r a K := by
  obtain ⟨L,hL,hcut⟩ := ordinary_patches r
  obtain ⟨d,hd,hdig⟩ := digit_predict r
  obtain ⟨K,hK,ho⟩ := hobs
  let a := L+d
  have ha : 1 ≤ a := by unfold a; omega
  refine ⟨a,K,ha,hK,?_⟩
  intro n hn
  obtain ⟨R,hR⟩ := hcut n hn
  obtain ⟨S,hS⟩ := hdig n hn
  refine ⟨max R S,?_⟩
  intro p m _ hp U Z₀ y P L₀ E h
  obtain ⟨j,F,hj,hF,he,hgood⟩ := hR ((le_max_left _ _).trans hp) h
  obtain ⟨T,hT,hb,hy⟩ := h.corrections
  obtain ⟨u,k,γ,V,ρ,w,H,hpr,hu,hit⟩ :=
    hS ((le_max_right _ _).trans hp) Z₀ U T h.lifts h.base_integer hT hb
  have h₁ : L*n ≤ a*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h₂ : d*n ≤ a*n := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h₃ : n ≤ a*n := Nat.le_mul_of_pos_left _ ha
  have hpr' := predict_up hpr h₂
  have hj' (i) := (hj i).mono (pow_le_pow_right₀ (by norm_num) h₁)
  refine ⟨u,k,γ,V,ρ,w,H,j,F,hpr',hj',hF,(eps_le h₁).trans he,hu,?_,?_⟩
  · intro b i
    exact observed (fun _ hc => ho (hn.trans h₃) (h.lifts.size.trans h₃) U hc hpr') hj' P b i
  intro q hq
  obtain ⟨hmean,D,hD,hbd,hA⟩ := hgood q hq
  refine ⟨(eps_le h₁).trans hmean,?_,D,hD,fun i b =>
    (hbd i b).trans (Nat.pow_le_pow_right (by decide) h₁),hA⟩
  intro x ω v hv
  obtain ⟨hv',hs⟩ := hit q x (y q) (hy q) ω v hv
  exact ⟨hv',(eps_le h₂).trans hs⟩

#print axioms prepare
end Cyclic.Orders.Flag.Coherence
end
