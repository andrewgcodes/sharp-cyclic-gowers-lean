import OrdersFibreDilation
import OrdersNetworkLiftBinary

/-! An integral box with errors in scalar-invariant balls. The cost index
bounds both the side in bits and the error radius in the scaled metric. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

def Close (B : Balls V) (P : Fin k → V) (n : ℕ) := Thick B n (IBox n P)
variable {P : Fin k → V} {x y : V} {a : ℕ}

section
omit [Module ℚ V]
lemma Close.of_near (h : B.near n x) : Close B P n x :=
  ⟨0,IBox.zero _ _,by rwa [sub_zero]⟩
lemma Close.mono (h : Close B P n x) (hle : n ≤ m) : Close B P m x :=
  Thick.mono h hle (fun _ hz => hz.mono hle)

lemma Close.neg (h : Close B P n x) : Close B P n (-x) := by
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := h
  refine ⟨-Denom.Exact.ev P z,⟨-z,fun i => by simpa using hz i,?_⟩,?_⟩
  · simp [Denom.Exact.ev,sum_neg_distrib]
  · rw [neg_sub_neg]
    exact B.symm he

lemma Close.add (hx : Close B P n x) (hy : Close B P m y) : Close B P (n+m+1) (x+y) := by
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hx
  obtain ⟨_,⟨w,hw,rfl⟩,hf⟩ := hy
  refine ⟨Denom.Exact.ev P z + Denom.Exact.ev P w,⟨z+w,?_,?_⟩,?_⟩
  · intro i
    rw [Pi.add_apply,pow_succ,mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((hz i).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      ((hw i).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  · simp [Denom.Exact.ev,add_smul,sum_add_distrib]
  · rw [add_sub_add_comm]
    exact B.mono (by omega) (B.triangle he hf)

lemma Close.sub (hx : Close B P n x) (hy : Close B P m y) : Close B P (n+m+1) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
end

lemma Close.scale (hx : Close B P n x) (hB : Short.Lift.Stable B) (q : ℚ) :
    Close B (fun i => q • P i) n (q • x) := by
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hx
  refine ⟨q • Denom.Exact.ev P z,⟨z,hz,?_⟩,?_⟩
  · simp only [Denom.Exact.ev,smul_sum,smul_comm q]
  · rw [← smul_sub]; exact hB _ he

lemma Close.multiple (hx : Close B P n x) (hB : Short.Lift.Stable B) (ha : a ≤ 2^j) :
    Close B P (n+j) (a • x) := by
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hx
  refine ⟨a • Denom.Exact.ev P z,⟨_,?_,ev_scale _ _ _⟩,?_⟩
  · rw [Nat.add_comm]
    exact scale_bound hz ha
  · rw [← smul_sub]
    exact B.mono (by omega) (stable_nat hB a he)

lemma Close.unscale (hx : Close B P n (a • x)) (hB : Short.Lift.Stable B) (ha : 0 < a) :
    Close B (fun i => (a:ℚ)⁻¹ • P i) n x := by
  have he := hx.scale hB (a:ℚ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity : (a:ℚ) ≠ 0)] at he

lemma zero_word (h : Uses n ({0} : Finset V) x) : x = 0 := by
  obtain ⟨d,_,A,hA,q,z,hq,_,_,he⟩ := h
  have hu (i) : A i = 0 := mem_singleton.mp (hA i)
  rw [← Nat.cast_smul_eq_nsmul ℚ] at he
  simp only [Denom.Exact.ev,hu,smul_zero,sum_const_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (by positivity)

lemma error_dil (hB : Short.Lift.Stable B) (f : H → V)
    (hf : ∀ x y, B.near t (Cube.defect f x y)) (ha : a < 2^j) (x : H) :
    B.near ((5*j+1)*t) (dil a f x) := by
  obtain ⟨z,hz,he⟩ := binary B hB {0} f (fun u v =>
    ⟨0,mem_singleton_self _,by rw [sub_zero]; exact hf _ _⟩) ha x
  rw [zero_word hz,sub_zero] at he
  exact he

lemma rep_defect (P : Fin k → V) (β : H →+ Tor k) (x y : H) :
    IBox 2 P (Cube.defect (fun v => read P (rep (β v))) x y) := by
  let w := rep (β x) + rep (β y) - rep (β (x+y))
  have hi : Integral w := by simp [w,Integral,res_rep]
  have hb : Bound (↑(2^2:ℕ)) w :=
    (((rep_bound _).add (rep_bound _)).sub (rep_bound _)).mono (by norm_num)
  obtain ⟨z,hz⟩ := integral_vec hi
  change Bound _ (rep (β x) + rep (β y) - rep (β (x+y))) at hb
  refine ⟨z,bound_rat_iff.mp (hz ▸ hb),?_⟩
  rw [Cube.defect,← map_add,← map_sub,show rep (β x) + rep (β y) - rep (β (x+y)) = rat z from hz]
  exact eval_int _ _

#print axioms rep_defect
end Coarse
end Cyclic.Orders.Agreement
end
