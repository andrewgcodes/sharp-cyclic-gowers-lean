import OrdersBracketNearFourPrefixUpdate
import OrdersBracketNearFourPrefixRates

/-! The high-probability event under the observed batch law cannot
have exponentially small independent probability at the stated KL
budget. Thus some large subset has a popular fresh-label update. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace Kernel

theorem prefix_lemma : Prefix := by
  intro A hA ε hε hε'
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (eps_pos (14*A+1))
    (by linarith only [hε] : 1-ε < 1)
  let C := 14*A+1+b
  have hC : 1 ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro n m hn hm I Ω V _ _ p μ F R hbatch hdom hkl S P N hN hS hf
  by_contra h
  have hh (D : Finset V) (hd : D ⊆ S) (hs : N ≤ 2^(A*n)*D.card) :
      p.probability (Prefix.gentle P D ε) ≤ eps (C*n) := by
    exact le_of_not_ge (fun hge => h ⟨D,hd,hs,hge⟩)
  have hμ := Prefix.rare hbatch hε' (eps_pos _).le (b*n) hN hS hh
  have hn' : 1 ≤ m := (Nat.mul_pos hC (by omega : 0 < n)).trans_le hm
  have ht := Prefix.decay_batch hε' hb.le hn (show 14*A+1 ≤ C by unfold C; omega)
    ((Nat.mul_le_mul_right n (show b ≤ C by unfold C; omega)).trans hm)
  exact Prefix.kl_contradiction (Nat.mul_pos (Nat.mul_pos hA hn') (by omega : 0 < n))
    F μ hdom hkl (fun f => N ≤ 2^(A*n)*(Prefix.cut P R S f).card) hf (hμ.trans ht)

#print Prefix
#print axioms prefix_lemma
end Kernel
end Cyclic.Orders.NearFour
end
