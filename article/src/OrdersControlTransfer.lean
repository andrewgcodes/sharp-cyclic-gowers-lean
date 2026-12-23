import OrdersControlTransferFinite
import ControlPeriodTransfer

/-!
# The cyclic upper bound in all fixed orders from a finite prime family

One exponent controls both correlation and dimension. The Lipschitz
budget is fixed for each threshold before the cyclic order is chosen.
-/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false

namespace Transfer
variable {s n C : ℕ} {δ T : ℝ}

def expBound (s C : ℕ) :=
  ((2+(s-1)*(C*13^C))^(s-1))^2 + C*(s-1)*2 + 13*C

lemma dim_param (s C : ℕ) (ht : 1 ≤ T) (hn : (n:ℝ) ≤ 13*T) :
    (dimension s (C*n^C) : ℝ) ≤ expBound s C * T^expBound s C := by
  let k := s-1
  let b := 2 + k*(C*13^C)
  have hk : C*k*2 ≤ expBound s C := by unfold expBound k;omega
  have hc : ((b^k)^2:ℕ) ≤ expBound s C := by unfold expBound b k;omega
  have hpos := zero_le_one.trans ht
  have hbase : 2+(k:ℝ)*(C*(n:ℝ)^C) ≤ (b:ℝ)*T^C := by
    calc
      _ ≤ 2*T^C + (k:ℝ)*(C*(13*T)^C) := by
        refine add_le_add (by linarith [one_le_pow₀ (n := C) ht]) ?_
        gcongr
      _ = _ := by unfold b;push_cast;rw [mul_pow];ring
  change ((((2+k*(C*n^C))^k)^2 : ℕ) : ℝ) ≤ _
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase k) 2).trans ?_
  rw [mul_pow,mul_pow,← pow_mul T C k,← pow_mul T]
  refine mul_le_mul ?_ (pow_le_pow_right₀ ht hk) (by positivity) (by positivity)
  exact_mod_cast hc

lemma choose (hδ : 0 < δ) (hu : δ ≤ 1) (s C : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ eps n ≤ δ/2048 ∧
      (dimension s (C*n^C):ℝ) ≤ expBound s C * (Real.logb 2 (2/δ))^expBound s C ∧
      (δ/2)^expBound s C ≤ eps (C*n) := by
  obtain ⟨ht,m,hm,hle,hd,hc⟩ := Control.Period.choose_scale hδ hu
  have hstep : eps (m+1) = 1/(2:ℝ)^m/2 := by rw [eps,pow_succ,div_div]
  refine ⟨m+1,by omega,by rw [hstep];linarith,dim_param s C ht (by push_cast;linarith),?_⟩
  have he : (δ/2)^13 ≤ eps (m+1) := by
    rw [hstep,show 13 = 12+1 from rfl,pow_succ]
    exact (mul_le_mul hc (show δ/2 ≤ 1/2 by linarith) (by positivity) (by positivity)).trans_eq
      (by ring)
  have hp : 13*C ≤ expBound s C := by unfold expBound;omega
  refine (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith) hp).trans ?_
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) he C).trans_eq ?_
  rw [eps,eps,div_pow,one_pow,← pow_mul,Nat.mul_comm C]

end Transfer

theorem upper_of_finite {s : ℕ} (hs : 2 ≤ s) (he : Transfer.UnitEmbed)
    (h : Transfer.FinitePrime s) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^C ∧
          ∃ G : Model d, G.step = s-1 ∧ G.Realized ∧ ∃ a : G.Point, a^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
              LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨C,hC,hp⟩ := Transfer.dyadic hs he h
  let E := Transfer.expBound s C
  have hexp : 1 ≤ E := by unfold E Transfer.expBound;omega
  have aux (δ : ℝ) :
      ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : ℕ) [NeZero N], 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
        ∃ D : ℕ, (D:ℝ) ≤ E*(Real.logb 2 (2/δ))^E ∧
          ∃ g, Transfer.Periodic s D B g ∧ (δ/2)^E ≤ Gowers.corr f g := by
    by_cases hv : 0 < δ ∧ δ ≤ 1
    · obtain ⟨n,hn,hd,hdim,hcorr⟩ := Transfer.choose hv.1 hv.2 s C
      obtain ⟨B,hB,hN⟩ := hp n hn
      refine ⟨B,hB,?_⟩
      intro N _ _ _ f hf hu
      obtain ⟨g,hg,hc⟩ := hN N δ hd f hf hu
      exact ⟨_,hdim,g,hg,hcorr.trans hc⟩
    exact ⟨1,le_rfl,fun _ _ ha hb => (hv ⟨ha,hb⟩).elim⟩
  choose B hB hN using aux
  refine ⟨E,B,hexp,hB,?_⟩
  intro N _ δ hδ hu f hf hU
  obtain ⟨D,hD,g,hg,hc⟩ := hN δ N hδ hu f hf hU
  obtain ⟨d,hd,hg'⟩ := hg.realize (zero_le_one.trans (hB δ)) hc
  exact ⟨d,(Nat.cast_le.mpr hd).trans hD,hg'⟩

#print axioms Transfer.dim_param
#print axioms upper_of_finite
end Cyclic.Orders.Nil
