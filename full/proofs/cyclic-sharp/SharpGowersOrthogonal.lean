import SharpGowersWeights
import SharpCoordChar

/-!
The test phase has positive sign because the translated factor of the
multiplicative derivative is conjugated. The support conditions permit
lifting the modular relations to exact integer relations.
-/
noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

open scoped Classical
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {d n p : ℕ} [NeZero p]

open Gowers (U delta cube mixed)

def masked (P : Prop) (k : Z d) (z : Grid p d) : ℂ := if P then phase k z else 0
def mask (A : H → Prop) (q : H → Z d) (z : Grid p d) (x : H) := masked (A x) (q x) z

omit [Fintype H] [AddCommGroup H] in
theorem mask_unit (A : H → Prop) (q : H → Z d) (z : Grid p d) (x : H) :
    ‖mask A q z x‖ ≤ 1 := by unfold mask masked; split <;> simp

theorem mask_sub (P Q : Prop) (k l : Z d) (z : Grid p d) :
    masked P k z * conj (masked Q l z) = masked (P ∧ Q) (k-l) z := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [masked,hP,hQ,phase_sub_left]

theorem masked_mean (P : Prop) (k : Z d) {S : Finset (Z d)}
    (hc : honest p S) (hk : P → k ∈ S) :
    (𝔼 z : Grid p d, masked P k z) = if P ∧ k = 0 then (1:ℂ) else 0 := by
  by_cases h : P
  · simp only [masked,h,if_true,phase_expect_of_mem hc (hk h),true_and]
  · simp [masked,h]

theorem square_four (F : H → ℂ) :
    (↑(U 2 F ^ 4) : ℂ) = 𝔼 x, 𝔼 h, 𝔼 y, delta h F x * conj (delta h F y) := by
  have he : U 2 F ^ 4 = 𝔼 h, ‖𝔼 x, delta h F x‖ ^ 2 := by
    simpa only [Gowers.U_one] using! Gowers.U_succ (d := 1) (by decide) F
  rw [he,Complex.ofReal_expect]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun h _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj, Gowers.conj_expect, Fintype.expect_mul_expect]

theorem square_exact (A : H → Prop) (q : H → Z d) {S : Finset (Z d)}
    (hq : ∀ x, A x → q x ∈ S) (hc : honest p (diff (diff S))) :
    (𝔼 z : Grid p d, U 2 (mask A q z)^4) = Cube.pr (sqGood A q) := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_expect,Gowers.pr_expect, Complex.ofReal_expect]
  simp only [square_four]
  rw [expect_comm, Gowers.expect_prod]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm, Gowers.expect_prod]
  refine expect_congr rfl fun h _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [delta,mask,mask_sub]
  rw [masked_mean _ _ hc (by
    rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact sub_mem_sub (sub_mem_sub (hq _ h1) (hq _ h2)) (sub_mem_sub (hq _ h3) (hq _ h4)))]
  by_cases he : sqGood A q (x,h,y)
  · rw [if_pos he,Complex.ofReal_one]; exact if_pos he
  · rw [if_neg he,Complex.ofReal_zero]; exact if_neg he

omit [Fintype H] in
theorem cube_mask (A : H → Prop) (q : H → Z d) (x a b c : H) (h : Fin 0 → H)
    (z : Grid p d) :
    cube (fun _ => mask A q z) (Fin.cons a (Fin.cons b (Fin.cons c h))) x =
    masked (Cube.internal A (x,a,b,c)) (Cube.delta q (x,a,b,c)) z := by
  simp only [Gowers.cube_cons, Gowers.cube_zero, mask, mask_sub]
  have hv : Cube.internal A (x,a,b,c) =
      (((A x ∧ A (x+c)) ∧ (A (x+b) ∧ A (x+b+c))) ∧
        ((A (x+a) ∧ A (x+a+c)) ∧ (A (x+a+b) ∧ A (x+a+b+c)))) := by
    apply propext
    rw [Cube.vtx, Cube.inCube]
    tauto
  rw [hv]
  simp only [Cube.delta, Cube.alt, Cube.vertex, Cube.shift, Cube.addAt, Bool.false_eq_true,
    if_true, if_false, zero_add, add_zero, add_assoc]

omit [Fintype H] in
theorem delta_mem (A : H → Prop) (q : H → Z d) {S : Finset (Z d)}
    (hq : ∀ x, A x → q x ∈ S) (u : Cube.Box H) (hu : Cube.internal A u) :
    Cube.delta q u ∈ diff (diff (diff S)) := by
  have h (i) := hq _ (hu i)
  exact sub_mem_sub
    (sub_mem_sub (sub_mem_sub (h _) (h _)) (sub_mem_sub (h _) (h _)))
    (sub_mem_sub (sub_mem_sub (h _) (h _)) (sub_mem_sub (h _) (h _)))

theorem cube_exact (A : H → Prop) (q : H → Z d) {S : Finset (Z d)}
    (hq : ∀ x, A x → q x ∈ S) (hc : honest p (diff (diff (diff S)))) :
    (𝔼 z : Grid p d, U 3 (mask A q z)^8) = Cube.pr (Cube.valid A q) := by
  apply Complex.ofReal_inj.mp
  have he (z : Grid p d) : (↑(U 3 (mask A q z)^8) : ℂ) =
      mixed (fun _ : Gowers.Slots 3 => mask A q z) := Gowers.U_pow (d := 3) (by decide) _
  rw [Complex.ofReal_expect,Gowers.pr_expect,Complex.ofReal_expect]
  simp only [he,mixed]
  conv_lhs => arg 2; ext z; rw [expect_comm]
  rw [expect_comm,Gowers.expect_prod]
  refine expect_congr rfl fun x _ => ?_
  conv_lhs => arg 2; ext z; rw [Gowers.expect_cons (d := 2)]
  rw [expect_comm,Gowers.expect_prod]
  refine expect_congr rfl fun a _ => ?_
  conv_lhs => arg 2; ext z; rw [Gowers.expect_cons (d := 1)]
  rw [expect_comm,Gowers.expect_prod]
  refine expect_congr rfl fun b _ => ?_
  conv_lhs => arg 2; ext z; rw [Gowers.expect_cons (d := 0)]
  rw [expect_comm]
  refine expect_congr rfl fun c _ => ?_
  simp only [cube_mask, Fintype.expect_const]
  rw [masked_mean _ _ hc (delta_mem A q hq _)]
  simp only [Cube.delta_zero]
  by_cases hv : Cube.valid A q (x,a,b,c)
  · rw [if_pos hv,Complex.ofReal_one]; exact if_pos hv
  · rw [if_neg hv,Complex.ofReal_zero]; exact if_neg hv

#print axioms square_exact
#print axioms cube_exact
end Cyclic.Sharp.Select
