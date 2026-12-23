import OrdersMomentsExactFourSkewAnalysis
import OrdersMomentsExactFourInitialDefs

/-! Apply the saturation lemma to the skew image. The output test
still ranges over all eligible future kernels and offsets. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers
open ProductKernel (eps_antitone)

namespace Skew
variable {p d r n C : ℕ} [Fact (Nat.Prime p)] {U : Fin d → ZMod p}
  {A : Fin r → ZMod p} {b : Fin r → ℤ} {f : ZMod p → ℂ}

def allowance (C : ℕ) := (300*(C+2)+2)*C + (8*(C+2)+4) + 1500*(C+2) + C

lemma allowance_le (C : ℕ) : C ≤ allowance C := Nat.le_add_left _ _
lemma radius_le (C n : ℕ) : 5*(25*(12*((C+2)*n))) ≤ allowance C*n := by
  have h : 1500 * (C+2) ≤ allowance C := by unfold allowance;omega
  exact (by rw [show 5*(25*(12*((C+2)*n))) = 1500*(C+2)*n by ring]
            exact Nat.mul_le_mul_right n h)

lemma count_le (hn : 2 ≤ n) (hd : d ≤ C*n^2) :
    (25*(12*((C+2)*n))+2)*d + 2*(4*((C+2)*n)+1+1) ≤ allowance C * n^3 := by
  have h₁ : 25*(12*((C+2)*n))+2 ≤ (300*(C+2)+2)*n := by nlinarith
  have h₂ : 2*(4*((C+2)*n)+1+1) ≤ (8*(C+2)+4)*n := by nlinarith
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) n))
  calc
    _ ≤ (300*(C+2)+2)*n*(C*n^2) + (8*(C+2)+4)*n^3 :=
      Nat.add_le_add (Nat.mul_le_mul h₁ hd) h₃
    _ = ((300*(C+2)+2)*C + (8*(C+2)+4))*n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold allowance;omega)

lemma small_image (hC : 1 ≤ C) (hn : 2 ≤ n) (hd : d ≤ C*n^2) (hr : r ≤ C*n^2)
    (hf : Bdd f) (hu : Contains U A b) (h : Test (C*n) f U (left A b)) :
    (univ.filter (Bohr U (eps (allowance C*n))) |>.image (skew A b)).card ≤
      2^(allowance C*n^3) := by
  have ht := h.mono (V := U) Set.Subset.rfl (Nat.mul_le_mul_right n (by omega : C ≤ C+2))
  have hi := image (by nlinarith : 2 ≤ (C+2)*n) (Saturate.rank_size hC hn hd)
    (Saturate.rank_size hC hn hr) hf hu ht
  refine (card_le_card (image_mono _ ?_)).trans
    (hi.trans (Nat.pow_le_pow_right (by decide) (count_le hn hd)))
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,Bohr.mono (mem_filter.mp hx).2 (eps_antitone (radius_le _ _))⟩

omit [Fact (Nat.Prime p)] in
lemma Contains.enlarge (hu : Contains U A b) {s : ℕ} {V : Fin s → ZMod p}
    (h : Set.range U ⊆ Set.range V) : Contains V A b :=
  ⟨h hu.one,fun i => h (hu.freqs i),fun i => h (hu.coeffs i),h hu.sum⟩

end Skew

open Skew in
theorem skew_of_initial (initial : InitialStep) : SkewStep := by
  intro B hB
  obtain ⟨C,hC,hi⟩ := initial B hB
  obtain ⟨E,hE,hs⟩ := saturation (allowance C) (hC.trans (allowance_le C))
  refine ⟨E+C,by omega,?_⟩
  intro n hn
  obtain ⟨P,hP⟩ := hi n hn
  obtain ⟨Q,hQ⟩ := hs n hn
  refine ⟨max P Q,?_⟩
  intro p _ hp d hd f U T hf hT D ξ hD hm hg
  obtain ⟨d',hd',r,hr,V,A,b,hu,ht⟩ :=
    hP ((le_max_left _ _).trans hp) hd f U T hf hT D ξ hD hm hg
  have hsize := small_image hC hn hd' hr hf hu ht
  obtain ⟨s,hs,W,hW,hw⟩ := hQ ((le_max_right _ _).trans hp)
    (hd'.trans (Nat.mul_le_mul_right _ (allowance_le C))) V (skew A b)
    hu.one hu.respects (by convert hsize using 1; congr 2; exact Subsingleton.elim _ _)
  refine ⟨s,hs.trans (Nat.mul_le_mul_right _ (by omega)),r,
    hr.trans (Nat.mul_le_mul_right _ (by omega)),W,A,b,
    ⟨hu.enlarge hW,?_,ht.mono hW (Nat.mul_le_mul_right n (by omega))⟩⟩
  intro t h
  exact sub_eq_zero.mp (hw t (h.mono (eps_antitone (Nat.mul_le_mul_right n (by omega)))))

#print axioms skew_of_initial
end Cyclic.Orders.NearFour.Exact
end
