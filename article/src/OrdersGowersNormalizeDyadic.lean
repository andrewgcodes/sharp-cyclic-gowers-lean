import OrdersGowersNormalizeRealize
import OrdersGowersNormalizeTransfer
import OrdersGowersNormalizeScale

/-! The scale exponent for the dimension does not need to pay for
the decay of correlation. Keep these two exponents separate. -/
noncomputable section
namespace Cyclic.Orders.Normalization
open Nil Gowers
open Sharp (eps)
open scoped NNReal
set_option autoImplicit false
variable {k : ℕ}

theorem dyadic (hk : 1 ≤ k) (hp : Fibre.Prime (k+1) (@Fibre.Test k))
    (hnorm : Normalize k) (hq : Period.Quant.Poly k) :
    ∃ D A : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ {N : ℕ} [NeZero N] {δ : ℝ},
      eps n ≤ δ/2048 → ∀ {f : ZMod N → ℂ}, (∀ x, ‖f x‖ ≤ 1) → δ ≤ U (k+1) f →
        Output k (n^D) f (eps (A*n)) := by
  obtain ⟨a,ha,ht⟩ := transport hk hp hq
  obtain ⟨b,_,hb⟩ := normalized_test hnorm
  refine ⟨a*b,a*b+1+a,?_⟩
  intro n hn N _ δ hd f hf hu
  obtain ⟨g,hg,hc⟩ := ht n hn hd hf hu
  have hB : 2 ≤ n^a := hn.trans (le_self_pow₀ (by omega) (by omega))
  have he : eps ((a*b+1+a)*n) = eps ((a*b+1)*n) * eps (a*n) := by
    rw [add_mul,eps,eps,eps,pow_add,div_mul_div_comm,one_mul]
  rw [he,pow_mul]
  refine hb hB hg hc (eps_pos _).le ?_
  rw [Nat.cast_pow,← pow_mul]
  exact shrink _ _ hn

theorem finish (hk : 1 ≤ k) (hp : Fibre.Prime (k+1) (@Fibre.Test k))
    (hnorm : Normalize k) (hq : Period.Quant.Poly k) : Goal.Normalized (k+1) := by
  obtain ⟨D,A,h⟩ := dyadic hk hp hnorm hq
  let C := 13^D + 13*A
  have hC : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr (by unfold C; positivity)
  refine ⟨D,C,fun _ => 1,hC,fun _ => le_rfl,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨n,hn,hd,hdim,hcorr⟩ := scale D A hδ (hu.trans (U_one_bound _ hf))
  obtain ⟨d,hd',G,hk',hG,a,ha,hi,F,L,hl,hw,hb,hc⟩ := h n hn hd hf hu
  have hs : (L:ℝ) ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg (F (G.project 0)))).trans (hb _)
  have hu' (x) : ‖F x‖ ≤ 1 := (le_add_of_nonneg_right L.coe_nonneg).trans (hb x)
  have hd'' : (d:ℝ) ≤ (n:ℝ)^D := by exact_mod_cast hd'
  exact ⟨d,hd''.trans hdim,G,hk',hG,a,ha,fun _ => hi,F,L,hs,hu',hl,hw,
    fun _ => hb,hcorr.trans hc⟩

#print axioms dyadic
#print axioms finish
end Cyclic.Orders.Normalization

namespace Cyclic.Orders
set_option autoImplicit false

theorem normalized_of_quant {r : ℕ} (hr : 1 ≤ r)
    (hp : Fibre.Prime (r+2) (@Fibre.Test (r+1))) (hn : Nil.Normalize (r+1))
    (hq : Nil.Period.Quant.Poly (r+1)) : Goal.Normalized (r+2) :=
  Normalization.finish (k := r+1) (by omega) hp hn hq

#print axioms normalized_of_quant
end Cyclic.Orders
end
