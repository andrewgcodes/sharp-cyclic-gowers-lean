import OrdersSeedPrime
import OrdersPartnersTransferAll

/-! Apply finite transfer to the guarded factors before
choosing a geometric model. The auxiliary prime may be
required to exceed any additional specified threshold. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}
variable {N C : ℕ}


lemma padding_bits (A : ℕ) (hn : 2 ≤ n) :
    eps ((A+6)*n) ≤ eps (A*n) / 2048 := by
  have he : eps (A*n+11) = eps (A*n) / 2048 := by
    rw [eps,eps,pow_add,div_div]
    norm_num
  rw [← he]
  exact eps_le (by rw [add_mul]; omega)

theorem chart_bound (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
      Nil.PrimeBound 4 (fun _ g => Signed (C*n^2) (C*n) g)
        P (eps (A*n)/2048) (eps (C*n)) := by
  obtain ⟨C,hC,H⟩ := prime_charts (A+6)
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H n hn
  refine ⟨P,?_⟩
  intro p _ hprime hp f hf hu
  let _ : Fact p.Prime := ⟨hprime⟩
  exact hP hp hf ((padding_bits A hn).trans hu)

def Pulled (C n P : ℕ) {N : ℕ} (g : ZMod N → ℂ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ 8*N ≤ p ∧
    ∃ (t : ZMod N) (q : Fin (copies N p)) (h : ZMod p → ℂ),
      Signed (C*n^2) (C*n) h ∧ Bdd h ∧ g = pullTest t q.val h

theorem large_charts (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (P N : ℕ) [NeZero N], 16 ≤ N →
    ∀ f : ZMod N → ℂ, Bdd f → eps (A*n) ≤ U 4 f →
    ∃ g, Pulled C n P g ∧ Bdd g ∧ eps (C*n) ≤ corr f g := by
  obtain ⟨C,hC,H⟩ := chart_bound A
  refine ⟨C,hC,?_⟩
  intro n hn P N _ hN f hf hu
  obtain ⟨M,hM⟩ := H n hn
  have hp : Nil.PrimeBound 4 (fun _ g => Signed (C*n^2) (C*n) g)
      (max M P) (eps (A*n)/2048) (eps (C*n)) := by
    intro p _ hprime hsize
    exact hM p hprime (le_of_max_le_left hsize)
  obtain ⟨p,hprime,hp',h8,t,q,h,hs,hb,hc⟩ :=
    Nil.transfer_large (by decide : 2 ≤ 4) hp hN hf hu
  exact ⟨pullTest t q.val h,⟨p,hprime,le_of_max_le_right hp',h8,t,q,h,hs,hb,rfl⟩,
    fun x => pullTest_bound hb t x q.val,hc⟩

#print axioms padding_bits
#print axioms chart_bound
#print axioms large_charts

end Cyclic.Orders.Joint.Seed
end
