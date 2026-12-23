import U3GowersBSG
import U3GowersSpectrum

/-! Exact graph energy via character orthogonality. -/

noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

def matchDiff (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (h x z : ZMod p) : Prop :=
  ((x ∈ A ∧ x+h ∈ A) ∧ (z ∈ A ∧ z+h ∈ A)) ∧
    ξ x - ξ (x+h) - (ξ z - ξ (z+h)) = 0

open scoped Classical

theorem phase_four (R : ZMod p → ℂ) :
    (↑(U 2 R ^ 4) : ℂ) = 𝔼 h, 𝔼 x, 𝔼 z, delta h R x * conj (delta h R z) := by
  have he : U 2 R ^ 4 = 𝔼 h, ‖𝔼 x, delta h R x‖ ^ 2 := by
    simpa only [U_one] using! U_succ (d := 1) (by decide) R
  rw [he,Complex.ofReal_expect]
  refine expect_congr rfl fun h _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj, conj_expect, Fintype.expect_mul_expect]

theorem match_expect (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    (𝔼 y, U 2 (graphPhase (· ∈ A) ξ y)^4) =
    𝔼 h, 𝔼 x, 𝔼 z, if matchDiff A ξ h x z then (1:ℝ) else 0 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_expect, phase_four]
  rw [expect_comm]
  refine expect_congr rfl fun h _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  have hh (y a : ZMod p) : graphPhase (· ∈ A) ξ y a = gate (a ∈ A) (ξ a) y := rfl
  simp only [delta,hh,gate_sub,gate_mean]
  by_cases ht : matchDiff A ξ h x z
  · rw [if_pos ht, Complex.ofReal_one]
    exact if_pos ht
  · rw [if_neg ht, Complex.ofReal_zero]
    exact if_neg ht

theorem match_count (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    num (fun v : ZMod p × ZMod p × ZMod p => matchDiff A ξ v.1 v.2.1 v.2.2) =
      ((Cube.points ξ A).addEnergy (Cube.points ξ A) : ℝ) := by
  unfold num addEnergy
  apply congrArg Nat.cast
  let F := fun s : ZMod p × ZMod p × ZMod p =>
    let h := s.1; let x := s.2.1; let z := s.2.2
    (((x,ξ x),(x+h,ξ (x+h))),((z+h,ξ (z+h)),(z,ξ z)))
  refine card_nbij F ?_ ?_ ?_
  · rintro ⟨h,x,z⟩ hs
    obtain ⟨⟨⟨hx,hxh⟩,hz,hzh⟩,he⟩ := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨?_,Prod.ext ?_ ?_⟩
    · have hv {u} (hu : u ∈ A) : (u,ξ u) ∈ Cube.points ξ A := by
        simp [Cube.points,hu]
      exact mem_product.mpr ⟨mem_product.mpr ⟨hv hx,hv hxh⟩,
        mem_product.mpr ⟨hv hzh,hv hz⟩⟩
    · change x + (z+h) = x+h+z
      abel
    · change ξ x + ξ (z+h) = ξ (x+h) + ξ z
      exact (sub_eq_sub_iff_add_eq_add.mp (sub_eq_zero.mp he)).trans (add_comm _ _)
  · rintro ⟨h,x,z⟩ _ ⟨h',x',z'⟩ _ he
    simp only [F, Prod.mk.injEq] at he
    obtain ⟨⟨⟨rfl,_⟩,hx,_⟩,_,rfl,_⟩ := he
    rw [add_left_cancel hx]
  · rintro ⟨⟨u,v⟩,w,z⟩ hs
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    simp only [mem_product,Cube.points,mem_image] at hs
    obtain ⟨⟨⟨x,hx,rfl⟩,⟨x',hx',rfl⟩⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩⟩ := hs
    change (x,ξ x)+(y,ξ y) = (x',ξ x')+(z,ξ z) at he
    obtain ⟨h1,h2⟩ := Prod.mk.inj (show (x+y,ξ x+ξ y)=(x'+z,ξ x'+ξ z) from he)
    have h3 : z+(x'-x) = y := by
      apply add_left_cancel (a := x)
      rw [h1]; abel
    refine ⟨(x'-x,x,z),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simp only [matchDiff, add_sub_cancel, h3]
      refine ⟨⟨⟨hx,hx'⟩,hz,hy⟩, sub_eq_zero.mpr (sub_eq_sub_iff_add_eq_add.mpr ?_)⟩
      exact h2.trans (add_comm _ _)
    · simp only [F, add_sub_cancel, h3]

theorem phase_energy (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    (𝔼 y, U 2 (graphPhase (· ∈ A) ξ y)^4) =
      ((Cube.points ξ A).addEnergy (Cube.points ξ A) : ℝ) / (p:ℝ)^3 := by
  rw [match_expect, ← match_count, num_sum]
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, ← sum_div, Fintype.sum_prod_type]
  rw [← div_mul_eq_div_div,← div_mul_eq_div_div]
  ring

#print axioms phase_energy
end Cyclic.U3.Analytic
