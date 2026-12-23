import OrdersOrderedNearFourCoordinates
import OrdersOrderedNearFourBand
import OrdersOrderedNearFourExtension
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift
open U3.Predict U3.Denom
open scoped Pointwise

variable [NeZero p]
theorem affine_integer {D : Finset (ZMod p)} (hn : 2 ≤ n)
    (v : ZMod p → Fin d → ℤ) (ha : (p:ℝ)/2^n ≤ len D)
    (hd : len (graph D v + graph D v) ≤ 2^n * len D)
    (hv : ∀ x ∈ D, ∀ i, (v x i).natAbs ≤ 2^n) (hsize : d ≤ n)
    (β : Vec d) (s : Fin d → ℤ) :
    ∃ (Z : ZMod p → Vec d) (C : Vec d), Lifts (23*n) Z ∧
      ∀ x ∈ D, ∀ i, Int.fract (affine β s x i) + (v x i:ℝ) = C i + Z x i := by
  obtain ⟨U,c,hu,hb,he⟩ := tag_extension hn v ha hd hv
  let L : (Fin d → ℤ) →+ Vec d :=
    ⟨⟨fun v i => (v i:ℝ),by funext; simp⟩,by intro v w;funext;simp⟩
  let Z := fun x => band β s x + L (U x)
  refine ⟨Z,fun i => Int.fract (β i) + (c i:ℝ),⟨by omega,?_,?_,?_⟩,?_⟩
  · intro x i
    have ht : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    change |band β s x i + (U x i:ℝ)| ≤ _
    apply (abs_add_le _ _).trans
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show n+2 ≤ 23*n by omega))
    rw [pow_add]
    linarith [band_bound β s x i,hb x i]
  · intro i
    refine ⟨s i,fun x => ?_⟩
    obtain ⟨m,hm⟩ := band_char β s i x
    refine ⟨m+U x i,?_⟩
    change band β s x i + (U x i:ℝ) = _
    rw [hm,Int.cast_add,add_assoc]
  · intro _
    have hu' := (ordered_regular.mp (band_reg (p := p) β s)).add
      (ordered_regular.mp (hu.map L))
    exact ordered_regular.mpr (hu'.mono (by omega))
  · intro x hx i
    change _ = _ + (band β s x i + (U x i:ℝ))
    rw [he _ hx,Pi.add_apply,Int.cast_add,band]
    ring

theorem wide_lifts {A : Finset (ZMod p)} {q : ZMod p → ℕ} (hn : 2 ≤ n)
    (h : Wide c n A q) :
    ∃ D ⊆ A, (p:ℝ)/2^((12*c+1)*n) ≤ len D ∧
      ∃ (d : ℕ) (Z : ZMod p → Vec d) (U : Vec d →ₗ[ℝ] ℝ) (C : ℝ),
        Lifts (23*((12*c+1)*n)) Z ∧ ∀ x ∈ D, (q x:ℝ) = C + U (Z x) := by
  obtain ⟨r,hr,D,hD,W,z,u,v,C,α,hd,hw,hg,hz,hres,he⟩ := h
  have hm := dim_le hn hr W hw
  have ht : n ≤ (12*c+1)*n := Nat.le_mul_of_pos_left _ (by omega)
  have hs : dim n W ≤ (12*c+1)*n := by rw [add_mul,mul_assoc]; omega
  let j := fun x => digits n p W (z x)
  have hdy : (p:ℝ)/2^((12*c+1)*n) ≤ len D :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (show c ≤ 12*c+1 by omega)))).trans hd
  have hg' := double_cost hr (show D ⊆ D from Subset.rfl)
    (show len D ≤ 4^r*len D from le_mul_of_one_le_left (Cube.len_nonneg _)
      (one_le_pow₀ (by norm_num))) W hm z hz hg
  obtain ⟨Z,b,hZ,hb⟩ := affine_integer (hn.trans ht) j hdy hg'
    (fun x _ i => (digits_bound n p W (z x) i).trans (Nat.pow_le_pow_right (by decide) ht))
    hs (U3.Denom.low n W u) (slope n W v)
  let a := coeff n W α
  let U := Fintype.linearCombination ℝ a
  refine ⟨D,hD,hdy,_,Z,(p:ℝ) • U,(p:ℝ)*(C/p - ∑ i, α i * W i + U b),hZ,?_⟩
  intro x hx
  have hx' := readout hn W u v α (z x) x (hz x hx) (hres x hx) C
  rw [← he x hx] at hx'
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [LinearMap.smul_apply, smul_eq_mul,← mul_add,add_assoc,← map_add]
  rw [mul_comm (p:ℝ)]
  apply (div_eq_iff hp).mp
  refine hx'.trans ?_
  congr 1
  rw [show U = Fintype.linearCombination ℝ a by rfl,Fintype.linearCombination_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [hb x hx i]
  exact mul_comm _ _

omit [NeZero p] in
theorem nat_lifts (a : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ {n p : ℕ} [NeZero p], 2 ≤ n → Nat.Prime p →
    ∀ (A : Finset (ZMod p)) (q : ZMod p → ℕ),
      (p:ℝ)/2^(a*n) ≤ len A →
      len (graph A (fun x => (q x:ℤ)) + graph A (fun x => (q x:ℤ))) ≤ 2^(a*n)*len A →
      ∃ D ⊆ A, (p:ℝ)/2^(b*n) ≤ len D ∧
        ∃ (d : ℕ) (Z : ZMod p → Vec d) (U : Vec d →ₗ[ℝ] ℝ) (C : ℝ),
          Lifts (b*n) Z ∧ ∀ x ∈ D, (q x:ℝ) = C + U (Z x) := by
  obtain ⟨c,hc⟩ := nat_stage a
  refine ⟨23*(12*c+1),by omega,?_⟩
  intro n p _ hn hp A q ha hd
  obtain ⟨D,hD,hm,h⟩ := wide_lifts hn (hc hn hp A q ha hd)
  rw [mul_assoc]
  exact ⟨D,hD,(div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))).trans hm,h⟩

end GraphLift
end Cyclic.Orders.NearFour
end
