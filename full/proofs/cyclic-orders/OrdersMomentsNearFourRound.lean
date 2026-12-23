import OrdersMomentsNearFourRoundError

/-! Rounding on the small-dimensional image. The estimate applies to
arbitrary additive targets. A relation need not be tested everywhere. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace SnapGrid

variable {E G I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  [Fintype J] {π : E →+ G} {h r A n : ℕ}

def digits (h : ℕ) := Icc (-(2:ℤ)^(4*h+6)) ((2:ℤ)^(4*h+6))

lemma digits_bound (h : ℕ) : Fintype.card ↥(digits h) ≤ 2^(4*h+8) := by
  rw [Fintype.card_coe,digits,Int.card_Icc,show 4*h+8 = 4*h+6+2 by omega,pow_add 2 (4*h+6) 2,
    Int.toNat_le]
  push_cast
  linarith only [one_le_pow₀ (n := 4*h+6) (by norm_num : (1:ℤ) ≤ 2)]

def table (P : Grid π J (width h)) : Finset G :=
  univ.image (fun v : J → ↥(digits h) => π (P.decode (fun j => (v j).1)))

lemma table_card (P : Grid π J (width h)) (hJ : Fintype.card J ≤ 2*h) :
    (table P).card ≤ 2^(24*h^2) := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fun]
  refine (Nat.pow_le_pow_left (digits_bound _) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left _ hJ).trans
  have hh : h ≤ h^2 := Nat.le_self_pow (by decide) _
  nlinarith only [hh]

theorem from_grid (P : Grid π J (width h)) (hJ : Fintype.card J ≤ 2*h)
    (f : I → G) :
    ∃ g : I → G, (∀ x, Close π (2*h) (f x - g x)) ∧ (table P).card ≤ 2^(24*h^2) ∧
      ∀ a b c d, Close π 16 (f a - f b - (f c - f d)) →
        g a - g b - (g c - g d) ∈ table P := by
  obtain ⟨v,hv⟩ := preimages π
  let u := fun i => v (f i)
  let g := fun i => f i - π (P.error (u i))
  refine ⟨g,fun i => ⟨P.error (u i),?_,?_⟩,table_card P hJ,?_⟩
  · exact (P.error_le _).trans (by exact_mod_cast hJ)
  · simp [g]
  intro a b c d hclose
  obtain ⟨z,hz,he⟩ := hclose
  obtain ⟨s,hs,hg⟩ := P.four hz (hv (f a) (f b) (f c) (f d) z he)
  let t : J → ↥(digits h) := fun j => ⟨s j,mem_Icc.mpr (abs_le.mp (hs j))⟩
  refine mem_image.mpr ⟨t,mem_univ _,?_⟩
  change π (P.decode s) = _
  rw [← hg]
  simp only [map_sub,he,g,u]
  abel

end SnapGrid

theorem round_graph : Rounding := by
  intro A hA
  refine ⟨24*A,by omega,?_⟩
  intro n _ E G I _ _ _ _ _ hdim π hπ f R hr
  obtain ⟨r,hle,⟨P⟩⟩ := SnapGrid.build π hπ
  have hj : Fintype.card (Fin r ⊕ Fin (finrank ℝ E)) ≤ 2 * finrank ℝ E := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨g,hg,hcard,h⟩ := SnapGrid.from_grid P hj f
  have h₁ : 24*(finrank ℝ E)^2 ≤ 24*A*n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hdim
  have h₂ : 2 * finrank ℝ E ≤ 24*A*n := by
    have hh : finrank ℝ E ≤ (finrank ℝ E)^2 := Nat.le_self_pow (by decide) _
    omega
  have hb : (2:ℝ)*finrank ℝ E ≤ 2^(24*A*n) := by
    exact_mod_cast h₂.trans (Nat.lt_two_pow_self (n := 24*A*n)).le
  exact ⟨g,SnapGrid.table P,fun x => (hg x).mono hb,
    hcard.trans (Nat.pow_le_pow_right (by decide) h₁),fun a b c d he => h a b c d (hr _ _ _ _ he)⟩

#print axioms SnapGrid.from_grid
#print axioms round_graph
end Cyclic.Orders.NearFour.Metric
end
