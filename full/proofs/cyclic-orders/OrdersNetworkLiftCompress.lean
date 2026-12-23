import OrdersNetworkLiftTags

/-! Compress the scaled relation list, then replace each chosen
column by a rational combination of the prescribed defect alphabet. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Cube Short Short.Lift
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {n j a b m d Q p e t : ℕ}
namespace LinearLift
variable {B : Balls V} {D : Finset V} {x y : V} {f : H → V}

open Counting Individual

lemma transfer (hs : Stable B) (U P : Fin d → V) (hU : ∀ i, B.near n (U i-P i))
    (c : Fin d → ℤ) : B.near (d*n) ((∑ i, c i • U i) - ∑ i, c i • P i) := by
  have h := sum_near B (fun i => (c i:ℚ) • (U i-P i)) (fun i => hs _ (hU i)) univ
  simp only [card_univ,Fintype.card_fin,Int.cast_smul_eq_zsmul,
    smul_sub,sum_sub_distrib] at h
  exact h

def tagBits (n : ℕ) := 110*(n^50+1)
def colBits (n : ℕ) := n^700000
def radius (n : ℕ) := 32*colBits n + colBits n * tagBits n

variable [Fintype H]
theorem compress (hn : 2 ≤ n) (hp : Nat.Prime p) (hlarge : 2^(n^50) < p)
    (hann : ∀ x : H, p^e • x = 0) (hs : Stable B)
    (hd : D.card ≤ 2^n) (h : Defects B D f) :
    ∃ g T, Correct B D n (n^50) f g T ∧
      ∃ d ≤ colBits n, ∃ (P : Fin d → V) (w : H → H → Fin d → ℤ),
         (∀ i, Uses (tagBits n) D (P i)) ∧ (∀ x y i, (w x y i).natAbs ≤ 1) ∧
         ∀ x y, B.near (radius n) (defect g x y - ∑ i, w x y i • P i) := by
  obtain ⟨a,ha,haj,hdiv⟩ := choose_divisors hn
  obtain ⟨S,U,Q,_,hS,hQ,hU,hu,hf⟩ := weighted_compression B (fun _ => True) f _
    (power_two hn) (.inl (h.cover hd)) hs.doubles 9 (n^50) (by positivity)
  have hsize : size H ≤ ((2:ℝ)^n)^360385 * num S := by
    have he : Real.exp (-(360385 * Real.log ((2:ℝ)^n))) = (((2:ℝ)^n)^360385)⁻¹ := by
      rw [Real.exp_neg,show (360385:ℝ) = (↑(360385:ℕ):ℝ) by norm_num,
        Real.exp_nat_mul,Real.exp_log (by positivity)]
    rwa [he,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (num S)] at hS
  obtain ⟨g,T,hg,hw⟩ := correct h hs hd hp hann ha (haj.trans hlarge) haj hdiv hsize
  have hq : Q ≤ colBits n := Nat.cast_le (α:=ℝ) |>.mp (hQ.trans (compression_length hn))
  let W := fun i => (a:ℚ)⁻¹ • cols U i
  have hv (i) : Near B D (tagBits n) (W i) := by
    have he := h.relation hs (hu (cols U i) (U.equivFin.symm i).property)
    exact (he.divide hs ha haj.le).mono (by unfold tagBits; omega)
  choose P hP hP' using hv
  have hc (x y) : ∃ c : Fin U.card → ℤ, (∀ i, (c i).natAbs ≤ 1) ∧
      B.near (32*Q) (defect g x y - ∑ i, c i • W i) := by
    simpa only [Int.cast_one,one_mul,one_smul,W] using
      scale_error B hs U _ ha (hf _ (hw x y)) 1
  choose w hb he using hc
  refine ⟨g,T,hg,_,hU.trans hq,P,w,hP,hb,?_⟩
  intro x y
  exact B.mono (Nat.add_le_add (Nat.mul_le_mul_left _ hq)
    (Nat.mul_le_mul_right _ (hU.trans hq))) (B.join (he x y) (transfer hs W P hP' (w x y)))

#print axioms compress
end LinearLift
end Cyclic.Orders.Agreement
end
