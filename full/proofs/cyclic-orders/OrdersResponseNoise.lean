import OrdersNetworkNearFour
import OrdersResponseExtract

/-! The number of partner draws is set by b before the exponent
of the sides. Each input rank can be cubic in the bit scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Denom.Exact NearFour NearFour.Mask Filter

def draws (b : ℕ) := 1+8*(3*b)

theorem wide_noise (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
      let n := t^b
      ∀ {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I] {d e : ℕ},
        d ≤ A*n^3 → e ≤ A*n^3 → ∀ (P : I → Fin d → G) (W : Fin e → G),
        ∃ (Z : Law G) (S : Finset G),
        (∀ m : ℕ, 1 ≤ m → m ≤ 2^n → (convPow Z m).H ≤ ↑(C*n*(1+e+d*t))) ∧
        (∀ v ∈ S, ∀ j : ℕ, j ≤ 2^n → (∑ x, |Z.mass (x+j•v)-Z.mass x|) ≤ 1/3) ∧
        99/100 ≤ Cube.pr (fun a : Fin (draws b) → I => ∀ v, (∀ i, ∃ x y,
          IBox (A*n) (P (a i)) x ∧ IBox (A*n) W y ∧ x+y=v) → v ∈ S) := by
  let m := 8*(3*b)
  let D := 2*m+4+A+2
  let F := Mask.factor D A
  have hf : 2 ≤ F := by unfold F Mask.factor;omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Extract.eventually_small (D*(A+A)*10000000+1) 4)
  refine ⟨D+F*D+F,N,by omega,?_⟩
  intro t ht htN
  dsimp only
  let n := t^b
  have htn : t ≤ n := Nat.le_self_pow (by omega) _
  have hn : 1 ≤ n := by omega
  let R := n*(2*m+4)+A*n
  have hR : R+2 ≤ D*n := by
    unfold R D
    rw [add_mul,add_mul,mul_comm n]
    have := Nat.le_mul_of_pos_right 2 hn
    omega
  intro G I _ _ _ _ d e hd he P W
  have hbig : ((R:ℝ)+2)*(d+e) < (↑(2^n:ℕ):ℝ)*slack := by
    have h₀ : (R+2)*(d+e)*10000000 < (2:ℕ)^n := by
      apply lt_of_lt_of_le _ (hN n (htN.trans htn))
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR (Nat.add_le_add hd he)))
      unfold n
      nlinarith only [show 0 < (t^b)^4 by positivity]
    rw [slack,← mul_div_assoc,mul_one,lt_div_iff₀ (by norm_num)]
    exact_mod_cast h₀
  have hL : (2:ℝ) ≤ (↑(F*t):ℝ) := by
    exact_mod_cast hf.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < t))
  have hsmall : (((R:ℝ)+2)*d+slack)/((↑(F*t):ℝ)^m) + 6*slack ≤ 1/100000 := by
    have hi : t^(3*b) = n^3 := by unfold n;rw [mul_comm 3,pow_mul]
    have hh : (R:ℝ)+2 ≤ (↑(D*t^(3*b)):ℝ) := by
      rw [hi]
      exact_mod_cast hR.trans (Nat.mul_le_mul_left D (Nat.le_self_pow (by decide : 3 ≠ 0) n))
    apply le_trans _ (Mask.contraction (A:=A) (D:=D) (b:=3*b) (d:=d) (by omega) ht
      (by rw [hi];exact hd))
    change _ ≤ ((↑(D*t^(3*b)):ℝ)*d+slack)/((↑(F*t):ℝ)^m) + 6*slack
    gcongr
  have hwidth : (2^n)^(2*m+4)*2^(A*n) ≤ (2:ℕ)^R := by
    unfold R
    rw [← pow_mul,← pow_add]
  obtain ⟨Z,hZ,hgood⟩ := noise m (2^(A*n)) (2^n) R P W
    Nat.one_le_two_pow hL slack_pos hwidth hbig hsmall (Mask.price htn hR)
  refine ⟨Z,safe Z (2^n),hZ,fun v hv j hj => (mem_filter.mp hv).2 j hj,?_⟩
  rw [draws,Nat.add_comm 1]
  exact hgood

#print axioms wide_noise
end Cyclic.Orders.Joint.Response
end
