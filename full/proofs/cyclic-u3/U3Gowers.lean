import U3GowersDiagonal

/-!
The sharp prime-order upper bound from the geometric coordinate theorem,
the predictor and the common-orbit guess family. The bit and dimension
budgets are linear in n, independently of the prime.
-/
noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

variable {r m d : ℕ}

def cost (r m : ℕ) := 4 * (2000 + (r + (m+m)))

theorem dyadic_eta (r m n : ℕ) :
    (1/(2:ℝ)^(r*n)) * ((1/2^(2000*n)) * (1/2^(m*n))^2) =
    1/2^((2000+(r+(m+m)))*n) := by
  rw [div_pow,one_pow,← pow_mul,one_div,one_div,one_div,← mul_inv,← mul_inv,← pow_add,
    ← pow_add]
  rw [one_div]
  congr 2
  ring

theorem cost_dim (r m : ℕ) (hn : 2 ≤ n) :
    r*n+(m*n+m*n)+(r*n+(m*n+m*n))+1 ≤ cost r m*n := by
  simp only [cost,Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_add]
  omega

theorem cost_lip (r m : ℕ) (hn : 2 ≤ n) :
    (2:ℝ)^(r*n+(m*n+m*n)+5) + 2^(r*n+(m*n+m*n)+5) + 8 ≤ 2^(cost r m*n) := by
  let t := r*n+(m*n+m*n)+5
  have h : t+2 ≤ cost r m*n := by
    unfold t cost
    rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_add]
    omega
  apply le_trans _ (two_mono h)
  have he := two_mono (show 3 ≤ t by unfold t; omega)
  change (2:ℝ)^t + 2^t + 8 ≤ _
  rw [pow_add _ t 2]
  linarith

theorem mix_test [Fact (Nat.Prime p)] (hn : 2 ≤ n) (hp : 2 < p)
    {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {D : Finset (ZMod p)} {v : ZMod p → Fin d → ℤ} {ξ : ZMod p → ZMod p}
    {k : ℕ} {γ : Fin k → ZMod p} {ν : ZMod p → (Fin d → ℤ) → ℝ}
    (hm : ∀ a ∈ D, 1/(2:ℝ)^(2000*n) ≤ mass f a (ξ a))
    (hk : k ≤ r*n) (hν : Predict.Good (r*n) D v γ ν) (hB : Guess.Family (m*n) D v ξ) :
    ∃ F, Test (cost r m*n) ((2:ℝ)^(cost r m*n)) F ∧
      1/(2:ℝ)^(cost r m*n) ≤ corr (fun x => ↑(f x)) F := by
  obtain ⟨B,h,hb,he,hh,hc⟩ := hB
  obtain ⟨b,hb'⟩ := select_shift (by positivity) (by positivity) hν.1 hν.2.2.1 hm hh he
  rw [dyadic_eta] at hb'
  have ht := mix_line hν hk hb hc b
  have hu (a y : ZMod p) : |realMix (D.image v) ν B b a y| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (mix_unit hν.1 hν.2.1 hb _ _ _)
  obtain ⟨F,hF,hcorr⟩ := diagonal_test hp hf hu ht (by positivity) (by positivity) hb'
  refine ⟨F,hF.mono (cost_dim _ _ hn) (cost_lip _ _ hn),?_⟩
  rw [div_pow,one_pow,← pow_mul] at hcorr
  rw [cost,Nat.mul_assoc,Nat.mul_comm 4]
  exact hcorr

theorem graph_eq (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    Cube.points (vertical ξ) A = Predict.graph A (fun x => ((ξ x).val:ℤ)) := by
  ext z
  simp [Cube.points,Predict.graph,vertical]

def PrimeReal : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
    ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) → 1/(2:ℝ)^n ≤ U 3 (fun x => ↑(f x)) →
    ∃ B, Test (C*n) ((2:ℝ)^(C*n)) B ∧ 1/(2:ℝ)^(C*n) ≤ corr (fun x => ↑(f x)) B

def Prime : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
    ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) → 1/(2:ℝ)^n ≤ U 3 f →
    ∃ B, Test (C*n) ((2:ℝ)^(C*n)) B ∧ 1/(2:ℝ)^(C*n) ≤ corr f B

theorem prime_real (hg : Denom.GraphTheorem) (hp : Predict.Statement) (hB : Guess.Statement) :
    PrimeReal := by
  obtain ⟨a,θ₁,hg⟩ := hg 2000
  obtain ⟨r,θ₂,hp⟩ := hp a
  obtain ⟨m,θ₃,hB⟩ := hB a
  refine ⟨cost r m,fun n hn => ⟨3 + θ₁ n + θ₂ n + θ₃ n, ?_⟩⟩
  intro p _ hq hl f hf hu
  let _ : Fact p.Prime := ⟨hq⟩
  obtain ⟨A,ξ,hA,hξ,hD⟩ := graph hn hf hu
  rw [graph_eq] at hD
  obtain ⟨d,hd,D,hsub,v,C,α,β,s,lo,h1,h2,h3,h4,h5,h6⟩ :=
    hg hn hq (by omega) A ξ hA hD
  obtain ⟨k,hk,γ,ν,hν⟩ := hp hn hq (by omega) D v h1 h2 h3
  have he := hB hn hq (by omega) hd D ξ v C α β s lo h4 h5 h6
  exact mix_test hn (by omega) hf (fun x hx => hξ x (hsub hx)) hk hν he

theorem prime (hg : Denom.GraphTheorem) (hp : Predict.Statement) (hB : Guess.Statement) :
    Prime := by
  obtain ⟨C,hC⟩ := prime_real hg hp hB
  refine ⟨C*2,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := hC (2*n) (by omega)
  refine ⟨P,?_⟩
  intro p _ hq hl f hf hu
  let R := Test (C*2*n) ((2:ℝ)^(C*2*n)) (N := p)
  have hr (r : ZMod p → ℝ) (hr : ∀ x, |r x| ≤ 1)
      (hb : 1/(2:ℝ)^n / 2 ≤ U 3 (fun x => ↑(r x))) :
      ∃ B, R B ∧ 1/(2:ℝ)^(C*2*n) ≤ corr (fun x => ↑(r x)) B := by
    rw [← div_mul_eq_div_div, ← pow_succ] at hb
    have h' := (one_div_le_one_div_of_le (by positivity) (two_mono
      (show n+1 ≤ 2*n by omega))).trans hb
    unfold R
    rw [Nat.mul_assoc]
    exact hP p hq hl _ hr h'
  exact real_reduction 3 hr (fun _ h => Test.conj h) hf hu

#print axioms mix_test
#print axioms prime_real
#print axioms prime
end Cyclic.U3.Analytic
