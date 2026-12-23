import SharpPartnersCount

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.Sharp.Partners
set_option autoImplicit false
variable {H J ι : Type} [AddCommGroup H] [Fintype H] [Fintype J] [Fintype ι]
  {d n p : ℕ}
  {lab : ι → Z d} {F : ι → H → ℂ} {χ : ι → J → ℂ}

open Gowers (U delta complex_CS)

def corner (a b c d : ℂ) := (a * conj b) * conj (c * conj d)

def square (f : H → ℂ) (z : Square H) :=
  corner (f (ul z)) (f (ur z)) (f (ll z)) (f (lr z))

lemma U2_formula (f : H → ℂ) :
    (↑(U 2 f ^ 4) : ℂ) = 𝔼 z, square f z := by
  have h : U 2 f ^ 4 = 𝔼 t, ‖𝔼 x, delta t f x‖^2 := by
    simpa only [Gowers.U_one,show (2:ℕ)^(1+1) = 4 by decide,pow_one] using Gowers.U_succ (by decide : 0 < 1) f
  rw [h,Complex.ofReal_expect]
  simp_rw [← Gowers.expect_sq]
  rw [expect_comm]
  simp_rw [expect_comm univ univ (fun t x => delta t f x * conj (delta t f (x+_)))]
  rw [Gowers.expect_prod]
  simp_rw [Gowers.expect_prod (α := H) (β := H)]
  simp only [square,corner,delta,ul,ur,ll,lr]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]
  exact expect_congr rfl (fun h _ => expect_congr rfl (fun k _ => by rw [show x+k+h=x+h+k by abel]))

lemma corner_mul (a b c d e f g h : ℂ) :
    corner (a*e) (b*f) (c*g) (d*h) = corner a b c d * corner e f g h := by
  simp only [corner,map_mul]
  ring

lemma corner_conj (a b c d : ℂ) :
    corner (conj a) (conj b) (conj c) (conj d) = conj (corner a b c d) := by
  simp only [corner,map_mul]

lemma corner_sum (a b c d : ι → ℂ) :
    corner (∑ i, a i) (∑ j, b j) (∑ k, c k) (∑ l, d l) =
      ∑ i, ∑ j, ∑ k, ∑ l, corner (a i) (b j) (c k) (d l) := by
  simp only [corner,map_mul,map_sum]
  simp only [← mul_sum,← sum_mul]

omit [Fintype H] [Fintype ι] in
def face (F : ι → H → ℂ) (i j k l : ι) (z : Square H) :=
  corner (F i (ul z)) (F j (ur z)) (F k (ll z)) (F l (lr z))

omit [Fintype H] [Fintype ι] in
lemma face_score (F : ι → H → ℂ) (i j k l : ι) (z : Square H) :
    ‖face F i j k l z‖^2 = score F i j k l z := by
  simp only [face,corner,score,prob,norm_mul,Complex.norm_conj,mul_pow,mul_assoc]

def translate (v : H) : Square H ≃ Square H :=
  Equiv.prodCongr (Equiv.addRight v) (Equiv.refl (H × H))

omit [Fintype ι] in
lemma shifted (F : ι → H → ℂ) (v : H) (i j k l : ι) :
    ‖𝔼 z, face F i j k l z * conj (face F i j k l (translate v z))‖ ≤
      𝔼 z, score F i j k l z := by
  have he : (𝔼 z, score F i j k l (translate v z)) = 𝔼 z, score F i j k l z :=
    Fintype.expect_equiv (translate v) _ _ (fun _ => rfl)
  have h := complex_CS (face F i j k l) (fun z => face F i j k l (translate v z))
  simp only [face_score,he,← sq] at h
  exact le_of_sq_le_sq h (expect_nonneg fun _ _ => score_nn _ _ _ _ _ _)

#print axioms U2_formula
#print axioms shifted

end Cyclic.Sharp.Partners
end
