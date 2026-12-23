import OrdersPreserveOpposite

/-! Multiply the same residual, all preceding terms
and each surviving law by the same scalar. -/
noncomputable section
namespace Cyclic.Orders.Joint.Preserve
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts StableGrid)
open NearFour.ShortGrid (Coeff)
open NearFour.Metric (Close)
open Joint.Scale (Row Coarse remove swapSet enlarge enlargeCost residualCost secondCost)
open Joint.Chart (Data)
open Joint.Chart.Data (laterBase)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m K C v w : ℕ} [NeZero p] {Z : ZMod p → Vec r}
    {G : Type} [AddCommGroup G] {π : Vec d →+ G} {L : ℝ}
    {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
    {F Y : ZMod p → Coeff r →+ G} {U V : ZMod p → Coeff r → G}
    (A : Data n K C Z) {frozen : Prop}

open Response (Point)
open Response.Return.Anchored.Plan.Packet (location point locate)
open Response.TripleSlope (entry companion Law)
open Response.Refine (Frame Good)
variable {i j l : Fin 3} {D : Point (ZMod p) → Prop} {g : Point (ZMod p) → G}
    (T : Frame p i j l)

variable {a b c : ℕ} {S : Point (ZMod p) → Prop}
    {B : ZMod p × ZMod p → Coeff r →+ G}
    {b₀ : ZMod p × ZMod p → Coeff r → G}

omit [NeZero p] in
lemma Fixed.multiply {U₀ : ZMod p → Coeff r} (h : Fixed π m D U₀ g i)
    (hs : ∀ z, S z → D z) (hc : c ≤ 2^a) (ha : a+m ≤ b) :
    Fixed π b S U₀ (fun z => c • g z) i := by
  intro x y hx hy h₀ h₁
  rw [← smul_sub]
  have hh := (h x y (hs _ hx) (hs _ hy) h₀ h₁).nsmul c
  exact hh.mono ((mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (c:ℝ) ≤ 2^a)
    (by positivity : (0:ℝ) ≤ 2^m)).trans (by rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) ha))

variable {A}

theorem GoodAt.multiply (h : GoodAt π m D A g i frozen)
    (hs : ∀ z, S z → D z) (hc : c ≤ 2^a) (ha : a+m ≤ b) :
    GoodAt π b S A (fun z => c • g z) i frozen := by
  rw [GoodAt] at h ⊢
  split <;> rename_i he
  · rw [if_pos he] at h
    exact h.multiply hs hc ha
  rw [if_neg he] at h
  exact h.mono hs hc ha

theorem GoodAt.restrict (h : GoodAt π m D A g i frozen)
    (hs : ∀ z, S z → D z) : GoodAt π m S A g i frozen := by
  simpa only [one_smul] using h.multiply hs
    (show 1 ≤ 2^0 by decide) (show 0+m ≤ m by omega)

theorem Given.restrict (h : Given π m D A g i B b₀)
    (hs : ∀ z, S z → D z) : Given π m S A g i B b₀ :=
  fun z hz => h z (hs z hz)

#print axioms GoodAt.multiply
#print axioms GoodAt.restrict
end Cyclic.Orders.Joint.Preserve
end
