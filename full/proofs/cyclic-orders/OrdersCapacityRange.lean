import OrdersChartData
import OrdersActivationScale

/-! Count short weighted sums of the lift tuple by the one
horizontal residue and a box of integer offsets. This bound
does not depend on the height of the lattice basis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}

def offsets (r n : ℕ) : Finset (Coeff r) :=
  Fintype.piFinset (fun _ => Icc (-(2:ℤ)^n) (2^n))

lemma in_offsets (u : Coeff r) (hu : ∀ i, |u i| ≤ 2^n) : u ∈ offsets r n :=
  Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (hu i))

lemma offsets_card : (offsets r n).card ≤ 2^((n+2)*r) := by
  have hc : (Icc (-(2:ℤ)^n) (2^n)).card ≤ 2^(n+2) := by
    rw [Int.card_Icc,pow_add _ n 2]
    have h : (0:ℤ) < 2^n := by positivity
    have h₁ : ((2^n:ℕ):ℤ) = 2^n := by push_cast; rfl
    omega
  rw [offsets,Fintype.card_piFinset]
  apply le_trans (prod_le_prod' (s:=univ) (fun _ _ => hc))
  rw [prod_const,card_univ,Fintype.card_fin,pow_mul]

def candidates (Z : ZMod p → Vec r) (n : ℕ) :=
  (univ ×ˢ offsets r n).image fun z => Z z.1 - fun i => ((z.2 i):ℝ)

theorem card_candidates (Z : ZMod p → Vec r) :
    (candidates Z n).card ≤ p*2^((n+2)*r) := by
  apply card_image_le.trans
  rw [card_product,card_univ,ZMod.card]
  exact Nat.mul_le_mul_left _ offsets_card

theorem lands {χ : Fin r → ZMod p} (hz : Lifts n Z)
    (hc : ∀ x, (x,Z x) ∈ graph χ) (u : ZMod p) (v : Vec r)
    (hv : (u,v) ∈ graph χ) (hb : ∀ i, |v i| ≤ 2^(n+H)) :
    v ∈ candidates Z (n+H+1) := by
  choose w hw using NearFour.ShortGrid.realize (hc u) hv
  have hh (i) : |w i| ≤ 2^(n+H+1) := by
    have he : |(w i:ℝ)| ≤ 2^(n+H+1) := by
      rw [← hw,pow_succ,mul_two]
      exact (abs_sub _ _).trans (add_le_add
        ((hz.bound u i).trans (pow_le_pow_right₀ (by norm_num) (by omega))) (hb i))
    exact_mod_cast he
  refine mem_image.mpr ⟨(u,w),mem_product.mpr ⟨mem_univ _,in_offsets w hh⟩,?_⟩
  funext i
  change Z u i - (w i:ℝ) = v i
  rw [← hw,sub_sub_cancel]

#print axioms card_candidates
#print axioms lands
end Cyclic.Orders.Joint.Capacity
end
