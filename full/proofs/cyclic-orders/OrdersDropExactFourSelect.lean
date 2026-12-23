import OrdersDropExactFourGrowth
import U3NetworkMoment

/-! Select one convolution time for both displacement and spectral count. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Fresh
open Law

variable {p a C n d m j : ℕ} [NeZero p]
  {A : Finset (Plane p)} {P : Fin d → ZMod p} {X Y Z : Law (Plane p)}


def factor (a C : ℕ) := 1000000000000 * (a+C+1)
def bits (a C : ℕ) := factor a C * (2*(factor a C+10)) + 1

lemma timing (a C : ℕ) (hn : 2 ≤ n) (hd : d ≤ a*n^2) :
    ∃ j t : ℕ, 2 ≤ t ∧ t+1 ≤ bits a C*n*(n+d) ∧ t*t ≤ (2^j)^16 ∧
      (2:ℝ)^j * (756000 * (↑(C*n)+(d:ℝ))) ≤ t/524288 ∧
      ↑(C*n*d)+(↑(C*n):ℝ) ≤ t/4 := by
  let B := factor a C
  obtain ⟨j,h₁,h₂⟩ := Mix.dyad (B*n)
  let M := 2^j
  have hl : B*n+10 ≤ M := by exact_mod_cast h₁
  have hu : M ≤ 2*(B*n+10) := by exact_mod_cast h₂
  have hbig : 1000000000000*(C+1) ≤ B := by unfold B factor; omega
  have hB : B ≤ M := (Nat.le_mul_of_pos_right B (show 0 < n by omega)).trans (by omega)
  have hM : n ≤ M := (Nat.le_mul_of_pos_left n (show 0 < B by omega)).trans (by omega)
  have ha : a ≤ M := by have : a ≤ B := by unfold B factor; omega
                        exact this.trans hB
  have hm : 2 ≤ M := by omega
  have hd' : d ≤ M^3 := hd.trans ((Nat.mul_le_mul ha (Nat.pow_le_pow_left hM 2)).trans_eq
    (by ring))
  have hs : n+d ≤ M^4 := calc
    _ ≤ M^3+M^3 := Nat.add_le_add (hM.trans (Nat.le_self_pow (by decide) _)) hd'
    _ ≤ _ := by rw [←mul_two,pow_succ M 3]; exact Nat.mul_le_mul_left _ hm
  let t := B*M*(n+d)
  have ht : t ≤ M^6 := (Nat.mul_le_mul (Nat.mul_le_mul_right M hB) hs).trans_eq (by ring)
  have hp : 1 ≤ B*M := Nat.mul_pos (by omega) (by omega)
  refine ⟨j,t,(show 2 ≤ n+d by omega).trans (Nat.le_mul_of_pos_left _ hp),?_ ,
    (Nat.mul_le_mul ht ht).trans ?_,?_,?_⟩
  · have hu' : M ≤ 2*(B+10)*n := hu.trans (by linarith only [hn])
    have ht' := Nat.mul_le_mul_right (n+d) (Nat.mul_le_mul_left B hu')
    have h1 : 1 ≤ n*(n+d) := Nat.mul_pos (by omega) (by omega)
    change B*M*(n+d)+1 ≤ (B*(2*(B+10))+1)*n*(n+d)
    linarith only [ht',h1]
  · rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 6+6 ≤ 16)
  · rw [le_div_iff₀ (by norm_num)]
    have h0 : 756000*(C*n+d)*524288 ≤ B*(n+d) := by
      have hh := Nat.mul_le_mul_right (n+d) hbig
      linarith only [hh,Nat.zero_le (C*d),Nat.zero_le (C*n),Nat.zero_le d,Nat.zero_le n]
    have hi : M*(756000*(C*n+d))*524288 ≤ t := by
      unfold t
      linarith only [Nat.mul_le_mul_left M h0]
    unfold M at hi
    exact_mod_cast hi
  · rw [le_div_iff₀ (by norm_num)]
    have hx : C*n*4 ≤ B*M :=
      by rw [mul_right_comm]; exact Nat.mul_le_mul (by omega) hM
    have h0 : (C*n*d+C*n)*4 ≤ t := by
      unfold t
      have hh := Nat.mul_le_mul_right (d+1) hx
      have hy := Nat.mul_le_mul_left (B*M) (show d+1 ≤ n+d by omega)
      linarith only [hh,hy]
    exact_mod_cast h0

lemma cost_input (X Z M : Law (Plane p)) : M.cost X ≤ M.cost (X.conv Z) := by
  have h := (M.conv X).cost_nonneg Z
  unfold Law.cost at *
  rw [conv_assoc] at h
  linarith

lemma Opt.select (h : Opt A Z X Y) (hz : Noise a C n d A P Z)
    (ha : A.Nonempty) (hn : 2 ≤ n) (hd : d ≤ a*n^2) :
    ∃ t : ℕ, 2 ≤ t ∧ t+1 ≤ bits a C*n*(n+d) ∧
      2*(copies (X.conv Z) t).cost X ≤ (1/512:ℝ)^2 ∧
      ((copies (X.conv Z) (t*t)).conv (uniform A ha)).H ≤ Real.log (len A) + (t:ℝ)*Real.log 2 := by
  obtain ⟨j,t,ht,hu,hle,hg,hi⟩ := timing a C hn hd
  have ht' : t+1 ≤ (2^j)^16 := (show t+1 ≤ t*t by nlinarith).trans hle
  have hpos : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  refine ⟨t,ht,hu,?_,?_⟩
  · have hc := (copies_cost (X.conv Z) t).trans ((h.upper hz ha (by omega) ht').trans hg)
    have h₁ := mul_le_mul_of_nonneg_left (cost_input X Z (copies (X.conv Z) t)) hpos.le
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hc,h₁]
  · have ht1 : 1 ≤ t*t := Nat.mul_pos (by omega) (by omega)
    have hh := (copies_plus (X.conv Z) (uniform A ha) ht1)
    have he := (h.upper hz ha ht1 hle).trans hg
    have h₁ := hz.add X _ h.1 (uniform_on ha)
    rw [conv_assoc,conv_comm (uniform A ha),←conv_assoc] at h₁
    have ht2 := mul_le_mul_of_nonneg_left log_bounds.1 hpos.le
    linarith only [hh,he,h₁,ht2,hi,hz.one,hpos]

#print axioms Opt.select
end Fresh
end Cyclic.Orders.NearFour.Exact
end
