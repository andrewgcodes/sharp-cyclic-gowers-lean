import OrdersContrastRows

/-! Choose one order after testing all available quadruples on the line. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G}
  {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G}
  {L : ℝ} (A : Data n K C Z)

set_option maxHeartbeats 2000000 in
theorem contrast_samples (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : 2^(12*v)+1 ≤ K) (hn : 2^n ≤ K)
    (hv : 1 ≤ v) (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : ∀ q x y, points P q x → points P q y → A.coarse x = A.coarse y →
      Close π (2^(m+4)) (alt4 F q (A.fine x) - alt4 F q (A.fine y)))
    (hl : Long π L) (hL : 2^(48*v+m+7) ≤ L)
    (S : ZMod p → Prop) (hS : ∀ s t, P (s,t) → S s) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(36*v) ∧ eps (48*v) ≤
      pr (NearQuad (bundle π A.weight) (2^(36*v+m+4)) S (fun s => q • A.pack (F s))) := by
  let B := 2^(12*v)
  have hb : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have h₁ : (B:ℝ)^4 * (4*2^(m+4)) ≤ L := by
    apply le_trans _ hL
    rw [show (B:ℝ) = 2^(12*v) by simp [B],← pow_mul,
      show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hr' : (B:ℝ)^3*2^(m+4) = 2^(36*v+m+4) := by
    rw [show (B:ℝ) = 2^(12*v) by simp [B],← pow_mul,← pow_add]
    congr 1
    omega
  have h₂ : 3*((B:ℝ)^3*2^(m+4)) ≤ L := by
    rw [hr']
    apply le_trans _ hL
    apply le_trans (mul_le_mul_of_nonneg_right
      (by norm_num : (3:ℝ) ≤ 2^2) (by positivity))
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let g := fun s => A.pack (F s)
  have H : eps (12*v) ≤ pr (fun q => Quad S q ∧ Admissible (bundle π A.weight)
      (B^3) (2^(36*v+m+4)) (alt4 g q)) := by
    refine (many hv hp).trans (Cube.pr_mono ?_)
    intro q hq
    refine ⟨selected hS hq,?_⟩
    rw [← hr']
    apply contrast_row A hK hC hr hB hb hn hs h hl h₁ h₂
    rw [mul_comm,← div_le_iff₀ (Nat.cast_pos.mpr hb)]
    simpa only [B,Nat.cast_pow,Nat.cast_ofNat,eps] using hq
  obtain ⟨q,hq,hb',he⟩ := Cells.single (Nat.one_le_pow 3 B hb) (Quad S) (alt4 g) H
  have e : B^3 = 2^(36*v) := by rw [show B=2^(12*v) from rfl,← pow_mul];congr 1;omega
  rw [e] at hb' he
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  refine ⟨q,hq,hb',?_⟩
  have hh : eps (48*v) ≤ pr (fun z => Quad S z ∧
      Close (bundle π A.weight) (2^(36*v+m+4)) (q • alt4 g z)) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(36*v))
    apply le_trans _ he
    rw [eps,eps,show 48*v=36*v+12*v by omega,pow_add]
    exact le_of_eq (by field_simp)
  unfold NearQuad
  simpa only [alt4,g,smul_add,smul_sub] using hh

#print axioms contrast_samples
end Cyclic.Orders.Joint.Scale
end
