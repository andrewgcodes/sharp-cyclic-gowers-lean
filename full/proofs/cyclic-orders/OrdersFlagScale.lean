import OrdersFlag

/-! The single-graph theorem with real K and the unrounded
passive exponent. L is rounded up only in the dyadic local hypothesis. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

open scoped NNReal

theorem single_graph_restart (r : ℕ) (hr : 2 ≤ r) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ K : ℝ, 2 ≤ K →
    let L := Real.logb 2 (2*K)
    ∃ R : ℕ, ∀ {p m d : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      (d:ℝ) ≤ A * L ^ (((r:ℝ)+1)/2) →
      ∀ {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
        {Z : ZMod p → Vec m} {T : Tensor r m} {b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ},
        Bdd f → ((∃ E ξ, Graph (A*⌈L⌉₊) f γ χ Z T b E ξ) ∨
          MassGraph (A*⌈L⌉₊) f γ χ Z T b) →
        ∃ k : ℕ, (k:ℝ) ≤ C * L^r ∧
          ∃ (a : Fin k → ℕ) (G : ∀ i, Nil.Model (a i)) (g : ∀ i, ℤ → Nil.Vec (a i)),
          (∀ i, a i ≤ C ∧ (G i).step ≤ r+1 ∧ (G i).PresentationHeight C ∧
            (G i).Rationality C ∧ (G i).Curve (g i)) ∧
          ∃ F : (∀ i, (G i).Space) → ℂ, Bdd F ∧ LipschitzWith ((2*K)^C).toNNReal F ∧
            1/(2*K)^C ≤ U (r+1) (fun x : ZMod p =>
              f x * F (fun i => (G i).project (g i x.val))) := by
  obtain ⟨J,hJ,H⟩ := log_restart r hr A ha
  let C := J*2^r+2*J
  refine ⟨C,by unfold C;omega,?_⟩
  intro K hK L
  have hbase : (2:ℝ)^L = 2*K := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hL : 1 ≤ L := by
    by_contra! h
    have e := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) h
    rw [hbase,Real.rpow_one] at e
    linarith
  have hLo := Nat.le_ceil L
  have hHi : (⌈L⌉₊:ℝ) ≤ 2*L := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L)]
  have h1 : 1 ≤ ⌈L⌉₊ := by exact_mod_cast hL.trans hLo
  obtain ⟨R,hR⟩ := H ⌈L⌉₊ h1
  refine ⟨R,?_⟩
  intro p m d _ hp hd f γ χ Z T b hf hg
  have hsq : d^2 ≤ A^2 * ⌈L⌉₊^(r+1) := by
    have e := pow_le_pow_left₀ (by positivity) hd 2
    rw [mul_pow,← Real.rpow_mul_natCast (by linarith : 0 ≤ L),Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Nat.cast_add_one,Real.rpow_natCast] at e
    exact_mod_cast e.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ L) hLo (r+1)) (by positivity))
  obtain ⟨Q,_,ho,hu⟩ := hR hp hsq hf hg
  obtain ⟨k,hk,a,G,g,hg',F,hF,hLip,hEval⟩ := ho.witness
  have hcost : (2:ℝ)^(J*⌈L⌉₊) ≤ (2*K)^C := by
    calc
      _ ≤ (2:ℝ) ^ (L*(C:ℝ)) := by
        rw [← Real.rpow_natCast, Nat.cast_mul]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        calc
          _ ≤ (J:ℝ) * (2*L) := mul_le_mul_of_nonneg_left hHi (by positivity)
          _ = L * ((2*J:ℕ):ℝ) := by push_cast;ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left ..)) (by linarith)
      _ = _ := by rw [Real.rpow_mul_natCast (by norm_num),hbase]
  have hJC : J ≤ C := by unfold C;omega
  refine ⟨k,?_,a,G,g,?_,F,hF,hLip.weaken ?_,?_⟩
  · calc
      _ ≤ ((J*⌈L⌉₊^r:ℕ):ℝ) := by exact_mod_cast hk
      _ ≤ (J:ℝ)*(2*L)^r := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hHi r) (by positivity)
      _ = ((J*2^r:ℕ):ℝ)*L^r := by push_cast;rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..))
        (pow_nonneg (by linarith) _)
  · intro i
    obtain ⟨hd',hs,ht,hq,hc⟩ := hg' i
    refine ⟨hd'.trans hJC,hs,fun j l z => (ht j l z).trans (Nat.cast_le.mpr hJC),?_,hc⟩
    intro j l z
    obtain ⟨q,hq,hq₁,hq₂⟩ := hq j l z
    exact ⟨q,hq,hq₁.trans hJC,hq₂.trans hJC⟩
  · apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_pow,NNReal.coe_ofNat,Real.coe_toNNReal ((2*K)^C) (by positivity)]
    exact hcost
  · simp_rw [hEval]
    exact (one_div_le_one_div_of_le (by positivity) hcost).trans hu

#print axioms single_graph_restart
end Cyclic.Orders.Flag
end
