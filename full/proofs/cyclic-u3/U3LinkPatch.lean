import U3LinkThin

/-! Count the two lattices separately. In the graph case translating by
points of the patch cancels the ambient density in the Fourier estimate. -/
noncomputable section
namespace Cyclic.U3.Lifts
open Finset U3Network Module
open Cube (len len_mono len_pos len_nonneg)
open scoped Classical Pointwise
set_option autoImplicit false
variable {p n c a : ℕ} [NeZero p] {A : Finset (Plane p)}

lemma count_loss {R S X Y : ℝ} (hR : 0 < R) (hX : 0 < X)
    (hs : 0 ≤ S) (hl : R/X ≤ Y) (h : S*Y ≤ 4*R) : S ≤ 4*X := by
  have ha := (mul_le_mul_of_nonneg_left hl hs).trans h
  rw [← mul_div_assoc,div_le_iff₀ hX] at ha
  apply le_of_mul_le_mul_right _ hR
  linarith

def bound (a c : ℕ) := a + 2*c + 2

lemma four_bound {m b : ℕ} (h : 2 + m ≤ b) : 4 * (2:ℝ)^m ≤ 2^b := by
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

namespace Patch

variable (P : Patch c n A)

def lat : Submodule ℤ (V P.Ω) := vectorSpan ℤ (↑(P.T.image (lift P.Ω P.o)) : Set (V P.Ω))

lemma lat_le : P.lat ≤ valid P.Ω := by
  rw [lat,vectorSpan,Submodule.span_le,Set.vsub_subset_iff]
  intro x hx y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  exact lift_sub_valid _ _ _

lemma lat_sub {x y : Plane p} (hx : x ∈ P.T) (hy : y ∈ P.T) :
    lift P.Ω P.o x - lift P.Ω P.o y ∈ P.lat :=
  vsub_mem_vectorSpan ℤ (s := (↑(P.T.image (lift P.Ω P.o)) : Set (V P.Ω)))
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

lemma count_freq (hn : 2 ≤ n) (ha : len A ≤ 2^(a*n^2)) :
    (Short.box P.lat ((p:ℝ)/32)).ncard ≤ 2^(bound a c*n^2) := by
  have hA := len_pos (P.nonempty.mono P.sub)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h := count_loss (sq_pos_of_pos hp) (by positivity) (Nat.cast_nonneg _) P.large
    (count_general P.lat_le)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply h.trans
  calc
    _ ≤ 4 * (2^(a*n^2) * (2:ℝ)^(c*n^2)) := by gcongr
    _ ≤ _ := by
      rw [← pow_add]
      apply four_bound
      unfold bound
      simp only [Nat.add_mul,Nat.mul_assoc]
      have : 2 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) n)
      omega

lemma count_graph (a : ℕ) (hn : 2 ≤ n) (hi : Set.InjOn Prod.fst (P.T : Set (Plane p))) :
    (Short.box (Short.K p (.inl false) P.lat) ((p:ℝ)/32)).ncard ≤ 2^(bound a c*n^2) := by
  have hA := len_pos (P.nonempty.mono P.sub)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨o,ho⟩ := P.nonempty
  have h := count_loss (sq_pos_of_pos hp) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (len_nonneg _)) P.large
    (count_horizontal P.lat_le ho hi P.arc)
  let z : ℝ := (Short.box (Short.K p (.inl false) P.lat) ((p:ℝ)/32)).ncard
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hz' := (mul_le_mul_of_nonneg_left P.mass hz).trans h
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hz'
  have h1 : z ≤ 4*((2:ℝ)^(c*n^2)*2^(c*n)) := by
    apply le_of_mul_le_mul_right _ hA
    exact hz'.trans_eq (by ring)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply h1.trans
  rw [← pow_add]
  apply four_bound
  unfold bound
  simp only [Nat.add_mul,Nat.mul_assoc]
  have h2 : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have h3 := Nat.mul_le_mul_left c h2
  omega

end Patch

#print axioms Patch.count_graph
#print axioms Patch.count_freq
end Cyclic.U3.Lifts
