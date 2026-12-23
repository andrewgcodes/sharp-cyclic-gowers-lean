import OrdersJointPrime

noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false

open Normalization

def CyclicRate (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ),
    Bdd f → eps t ≤ U (k+1) f → Output k (C*t^(k-1)) f (eps (C*t))

theorem Prime.dyadic {k : ℕ} (h : Prime k) (hk : 1 ≤ k) : CyclicRate k := by
  obtain ⟨A,hA,h⟩ := h 12 (by decide)
  let C := 2*A+18
  refine ⟨C,by unfold C;omega,?_⟩
  intro t ht N _ f hf hu
  obtain ⟨P,hP⟩ := h t ht
  let n := t
  have hn : 1 ≤ n := by unfold n; omega
  let T := fun p (g : ZMod p → ℂ) => ∀ hp : NeZero p, @Block p hp k (A*t^(k-1)) (A*n) g
  have hp : Nil.PrimeBound (k+1) T P (eps n / 2048) (eps (A*n)) := by
    intro p _ hpr hge g hg hδ
    let _ : Fact p.Prime := ⟨hpr⟩
    have hsmall : eps (12*n) ≤ eps n / 2048 := by
      have he : eps (n+11) = eps n / 2048 := by
        rw [eps,eps,pow_add,div_div]
        norm_num
      exact (eps_le (show n+11 ≤ 12*n by omega)).trans_eq he
    obtain ⟨u,hu,hb,hc⟩ := hP hge hg (hsmall.trans hδ)
    exact ⟨u,fun _ => @hu,hb,hc⟩
  let R := Orbit (N := N) k (C*t^(k-1)) (A*n+7)
  have hdim : A*t^(k-1) ≤ C*t^(k-1) := Nat.mul_le_mul_right _ (by unfold C; omega)
  have hsmall (hl : N < 16) (a : ZMod N) : R (chi a) :=
    small_orbit hk hl (Nat.mul_pos (by unfold C;omega) (Nat.one_le_pow _ _ (by omega))) (by omega) a
  have hpull (p : ℕ) (hpr : Nat.Prime p) (_ : P ≤ p) (_ : 8*N ≤ p)
      (u : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ)
      (hg : T p g) (hb : Bdd g) : R (pullTest u m.val g) := by
    let _ : NeZero p := ⟨hpr.ne_zero⟩
    exact Block.orbit (Block.mono (hg inferInstance) hdim
      (show A*n ≤ A*n+5 by omega)) hb u m
  obtain ⟨g,hg,_,hc⟩ := Nil.transfer (by omega : 2 ≤ k+1) hp R hsmall hpull hf hu
  have hl : eps (n+4) = eps n / 16 := by
    rw [eps,eps,pow_add,div_div]
    norm_num
  have ht' := ((le_min ((eps_le (show n+4 ≤ A*n+n+4 by omega)).trans_eq hl)
    (eps_le (by omega : A*n ≤ A*n+n+4))).trans hc)
  obtain ⟨d,hd,G,hs,hG,a,ha,hm,F,L,hf',hw,hf'',hρ⟩ := Orbit.normalize hg ht'
  refine ⟨d,hd,G,hs,hG,a,ha,hm,F,L,hf',hw,hf'',(eps_le ?_).trans hρ⟩
  change A*n+7+1+(A*n+n+4) ≤ C*n
  rw [show C = 2*A+18 from rfl,add_mul,mul_assoc]
  omega

#print axioms Prime.dyadic
end Cyclic.Orders.Joint
end
