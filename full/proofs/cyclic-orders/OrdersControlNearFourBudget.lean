import OrdersControlNearFourExtract
import OrdersControlNearFourCalculus
import OrdersApexNearFourMetric

/-! A common real budget for all three coordinate charts. The
enlargement exponent is independent of the edge and vertex counts. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period Tri.Quant
open Period.Quant (CurveBound)
variable {d : ℕ} {B U : ℝ}

structure Chart (R : Raw d) (B : ℝ) : Prop where
  chart : R.model.ChartBound B
  enc : BoxLip B 3 R.encode
  dec : BoxLip B 3 R.decode

lemma Chart.mono {R : Raw d} (h : Chart R U) (hle : U ≤ B) : Chart R B :=
  ⟨h.chart.mono hle,h.enc.mono hle le_rfl (zero_le_one.trans h.chart.one),
    h.dec.mono hle le_rfl (zero_le_one.trans h.chart.one)⟩

structure Budget {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]
    (B : ℝ) : Prop where
  four : 4 ≤ B
  curve : ∃ C ≤ B, CurveBound 3 C
  dimension : (dim (P.model m) : ℝ) ≤ B
  base : Chart (P.raw m) B
  jet : Chart (raw (P.model m)) B
  target : Chart ((raised P).raw m) B

theorem budget :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : Pattern ι) (m : ℕ) [NeZero m] {B : ℝ},
      2 ≤ B → (Fintype.card ι : ℝ) ≤ B → (P.dim m : ℝ) ≤ B → Budget P m (B^e) := by
  obtain ⟨C,hC⟩ := Period.Quant.curve_bound 3
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (max C 32) (by norm_num : (1:ℝ) < 2)
  obtain ⟨a,ha,base⟩ := Pattern.chart_bound
  obtain ⟨c,hc,jet⟩ := Raw.chartBound_poly_all 3
  let n := (l+1)*a
  let e := (n*8)*c
  have hn : l+1 ≤ n := Nat.le_mul_of_pos_right _ ha
  have he : n ≤ e := (Nat.le_mul_of_pos_right n (by decide : 0 < 8)).trans
    (Nat.le_mul_of_pos_right _ hc)
  refine ⟨e,by omega,?_⟩
  intro ι _ _ P m _ B hB hi hd
  have h1 : 1 ≤ B := by linarith
  have hp := zero_le_one.trans h1
  have hbig := hl.le.trans (pow_le_pow_left₀ (by norm_num) hB _)
  let R := B^(l+1)
  have hR : 32*B ≤ R := by
    unfold R
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hbig) hp
  have hR₁ : 2 ≤ R := by linarith
  have hRB : B ≤ R := by linarith
  have hW : R ≤ B^n := pow_le_pow_right₀ h1 hn
  have hE : B^n ≤ B^e := pow_le_pow_right₀ h1 he
  have hcR : C ≤ B^n := (le_max_left _ _).trans
    (hbig.trans (pow_le_pow_right₀ h1 (by omega)))
  have ht : ((raised P).dim m : ℝ) ≤ R := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (dim_bound P m)
    push_cast at hh
    linarith
  have hu : (Fintype.card (Node P) : ℝ) ≤ R := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (card_node P)
    push_cast at hh
    linarith
  have hj : (dim (P.model m) : ℝ) ≤ R := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (Period.dim_bound (P.model m))
    rw [P.step] at hh
    push_cast at hh
    linarith
  have old : Chart (P.raw m) (B^n) := by
    obtain ⟨h₁,h₂,h₃⟩ := base P m hR₁ (hd.trans hRB) (hi.trans hRB)
    rw [show B^n = R^a from pow_mul _ _ _]
    exact ⟨h₁,⟨Raw.encode_zero _,h₂⟩,⟨Raw.decode_zero _,h₃⟩⟩
  have new : Chart ((raised P).raw m) (B^n) := by
    obtain ⟨h₁,h₂,h₃⟩ := base (raised P) m hR₁ ht hu
    rw [show B^n = R^a from pow_mul _ _ _]
    exact ⟨h₁,⟨Raw.encode_zero _,h₂⟩,⟨Raw.decode_zero _,h₃⟩⟩
  have hm : B^n ≤ (B^n)^8 := le_self_pow₀ (one_le_pow₀ h1) (by decide)
  have hW₂ := hR₁.trans hW
  refine ⟨by linarith,⟨C,hcR.trans hE,hC⟩,hj.trans (hW.trans hE),old.mono hE,?_,new.mono hE⟩
  have hj' : (dim (P.model m) : ℝ) ≤ (B^n)^8 := hj.trans (hW.trans hm)
  obtain ⟨h₁,h₂,h₃⟩ := jet (hW₂.trans hm) hj' (raw (P.model m)) rfl
    (fun _ _ hx hy => Period.Quant.raw_growth (G := P.model m) hC hcR hW₂ old.chart hx hy)
  rw [show B^e = ((B^n)^8)^c by unfold e; rw [pow_mul,pow_mul]]
  exact ⟨h₁,⟨Raw.encode_zero _,h₂⟩,⟨Raw.decode_zero _,h₃⟩⟩

#print axioms budget
end Clock
end Cyclic.Orders.NearFour
end
