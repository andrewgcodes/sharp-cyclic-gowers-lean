import U3DescentDecoder

/-!
# The guessed-frequency family for the sharp cyclic U³ theorem (§5)

The polarization model uses 3d+1 copies of H₁. All unit-bounded
decoders use this same model and, after any affine restriction, the
same periodic generator. The mean of the clock tent is at least 1/256.
-/
noncomputable section
namespace Cyclic.U3.Guess
open Coord Finset
open scoped BigOperators
set_option autoImplicit false

variable {n p d a : ℕ}

def cost (a : ℕ) := 3*a+15

lemma dimension_le (hn : 2 ≤ n) (hd : d ≤ a*n) : dim d ≤ cost a*n := by
  rw [dim_eq,cost,add_mul,mul_assoc]
  omega

lemma cost_le (hn : 2 ≤ n) (hd : d ≤ a*n) :
    Real.sqrt 2 * lip n d * 3 ≤ (2:ℝ)^(cost a*n) := by
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have he : (d:ℝ)+1 ≤ 2^d := by
    exact_mod_cast (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  have hk : 13+d+n ≤ cost a*n := by
    rw [cost,add_mul,mul_assoc]
    omega
  unfold lip
  calc
    _ ≤ 2*(1024*(2:ℝ)^d*2^n)*3 := by gcongr
    _ = 6144*((2:ℝ)^d*2^n) := by ring
    _ ≤ 2^13*((2:ℝ)^d*2^n) := by gcongr; norm_num
    _ = (2:ℝ)^(13+d+n) := by rw [pow_add,pow_add,mul_assoc]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk

variable [NeZero p]

lemma mean_le (hn : 2 ≤ n) (hp : 16 ≤ p) :
    1/(2:ℝ)^(cost a*n) ≤ 𝔼 y : ZMod p, Gowers.cutoff y := by
  apply le_trans _ (Gowers.cutoff_mean hp)
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  apply le_trans (by norm_num : (256:ℝ) ≤ 2^8)
  exact pow_le_pow_right₀ (by norm_num) (by rw [cost,add_mul]; omega)

theorem family (hn : 2 ≤ n) (hp : 16 ≤ p) (hd : d ≤ a*n)
    (D : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (v : ZMod p → Fin d → ℤ)
    (C : ℝ) (α β : Vec d) (s : Fin d → ℤ) (lo : Vec d)
    (hv : ∀ x ∈ D, Small n (v x))
    (hq : Quarter D β s lo)
    (he : ∀ x ∈ D, ((ξ x).val : ℝ)/p =
      C + ∑ i, α i * (Int.fract (Denom.affine β s x i) + (v x i:ℝ))) :
    Family (cost a*n) D v ξ := by
  let C' := (p:ℝ)*C
  let α' : Vec d := fun i => (p:ℝ)*α i
  obtain ⟨F,hF,hread⟩ := decoders n C' α' hq
  refine ⟨fun i x y => F i (site C' α' β s x y),Gowers.cutoff,fun i _ _ => (hF i).1 _,
    ?_,mean_le hn hp,?_⟩
  · intro x hx y
    dsimp only
    rw [hread _ (hv x hx) x hx y,sample]
    exact congrArg (fun z => (Gowers.cutoff y:ℂ)*z) (character (he x hx) y)
  · have hl : 0 ≤ lip n d := le_trans (by norm_num) (lip_large n d)
    exact common_site (mul_nonneg (Real.sqrt_nonneg _) hl) (dimension_le hn hd)
      (cost_le hn hd) C' α' β s F hF

theorem statement : Statement := by
  intro a
  refine ⟨cost a,fun _ => 15,?_⟩
  intro n p d _ hn _ hp hd D ξ v C α β s lo hv hq he
  exact family hn hp hd D ξ v C α β s lo hv hq he

#print axioms family
#print axioms statement

end Cyclic.U3.Guess
