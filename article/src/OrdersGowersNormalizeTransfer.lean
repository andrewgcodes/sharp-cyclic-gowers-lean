import OrdersGowersNormalizeCircle

/-! Quantitative prime transfer in the same bit budget for all moduli.
The threshold for the auxiliary prime stays inside the argument. -/
noncomputable section
namespace Cyclic.Orders.Normalization
open Nil Gowers
open Sharp (eps)
set_option autoImplicit false
variable {k a b n : ℕ}

private lemma sizes (k a b n : ℕ) (hn : 2 ≤ n) :
    let C := a*b + (k+1+a) + 3
    7 ≤ n^C ∧ (n^a)^b ≤ n^C ∧ 1+k*n^a ≤ n^C := by
  intro C
  have hp : 0 < n := by omega
  have h₁ : k+1 ≤ n^(k+1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)
  refine ⟨(show 7 ≤ 2^3 by decide).trans ((Nat.pow_le_pow_left hn _).trans
    (Nat.pow_le_pow_right hp (by unfold C; omega))),?_,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right hp (by unfold C; omega)
  calc
    1+k*n^a ≤ (k+1)*n^a := by
      rw [add_mul,one_mul,add_comm]
      exact Nat.add_le_add_left (Nat.one_le_pow a n hp) _
    _ ≤ n^(k+1)*n^a := Nat.mul_le_mul_right _ h₁
    _ ≤ n^C := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hp (by unfold C; omega)

theorem transport (hk : 1 ≤ k) (hp : Fibre.Prime (k+1) (@Fibre.Test k))
    (hq : Period.Quant.Poly k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {N : ℕ} [NeZero N] {δ : ℝ},
      eps n ≤ δ/2048 → ∀ {f : ZMod N → ℂ}, (∀ x, ‖f x‖ ≤ 1) → δ ≤ U (k+1) f →
        ∃ g, Tracked k (n^C) g ∧ eps (C*n) ≤ corr f g := by
  obtain ⟨a,ha,hp⟩ := hp.bound
  obtain ⟨b,_,hq⟩ := hq
  let C := a*b + (k+1+a) + 3
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn N _ δ hd f hf hu
  obtain ⟨P,hP⟩ := hp n hn
  obtain ⟨hsmall,hbit,hdim⟩ := sizes k a b n hn
  have hB : 2 ≤ n^a := hn.trans (le_self_pow₀ (by omega) (by omega))
  have hpull (p : ℕ) (hpr : Nat.Prime p) (_ : P ≤ p) (_ : 8*N ≤ p)
      (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ)
      (hg : Fibre.Test k (n^a) g) (_ : ∀ x, ‖g x‖ ≤ 1) :
      Tracked k (n^C) (pullTest t m.val g) := by
    let _ : NeZero p := ⟨hpr.ne_zero⟩
    obtain ⟨d,hd,G,hk',hG,u,hu,F,hF,he⟩ := hg
    obtain ⟨hd',hs,hchart,ht⟩ := hq hB hd G hk' hG
    obtain ⟨v,R,hv,hi,hR,hval⟩ := ht hu hF t m
    have hle : (2:ℝ)^((n^a)^b) ≤ 2^(n^C) := pow_le_pow_right₀ (by norm_num) hbit
    have hdim' := hd'.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left k hd) 1).trans hdim)
    refine ⟨_,hdim',_,hs,hchart.mono hle,v,hv,hi,R,Transfer.weaken hR hle,?_⟩
    simpa only [show (fun y => F (u y)) = g from funext he] using hval
  obtain ⟨g,hg,_,hc⟩ := Nil.transfer (by omega) (hP δ hd) (Tracked k (n^C))
    (fun hN x => (small hk hN x).mono hsmall) hpull hf hu
  have hca : a ≤ C := by unfold C; omega
  have h₁ := eps_le (Nat.mul_le_mul_right n hca)
  have h₂ := eps_le (Nat.le_mul_of_pos_left n ha)
  exact ⟨g,hg,(le_min (h₁.trans (h₂.trans (by linarith [eps_pos n]))) h₁).trans hc⟩

#print axioms transport
end Cyclic.Orders.Normalization
end
