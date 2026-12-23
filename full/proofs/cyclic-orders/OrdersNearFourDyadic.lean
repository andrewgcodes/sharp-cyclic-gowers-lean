import OrdersNearFourTransfer

/-! The exponent in the dimension budget passes unchanged from
large primes to all moduli. The auxiliary prime is chosen last. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers Normalization
open Sharp (eps)
open scoped BigOperators ComplexConjugate
set_option autoImplicit false

def PrimeRate (b e : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ},
      Bdd f → eps (A*t^b) ≤ U 4 f →
      ∃ g, Block (C*t^e) (C*t^b) g ∧ Bdd g ∧ eps (C*t^b) ≤ corr f g

def RealRate (b e : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ},
      Glue.unit f → eps (A*t^b) ≤ U 4 (fun x => ↑(f x)) →
      ∃ g, Block (C*t^e) (C*t^b) g ∧ Bdd g ∧ eps (C*t^b) ≤ corr (fun x => ↑(f x)) g

variable {b e : ℕ}

theorem complex_rate (h : RealRate b e) : PrimeRate b e := by
  intro A _
  obtain ⟨C,hC,h⟩ := h (A+1) (by omega)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨P,hP⟩ := h t ht
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  let R := fun g : ZMod p → ℂ => Block (C*t^e) (C*t^b) g ∧ Bdd g
  have hr (g : ZMod p → ℝ) (hg : Glue.unit g)
      (hm : eps (A*t^b) / 2 ≤ U 4 (fun x => ↑(g x))) :
      ∃ u, R u ∧ eps (C*t^b) ≤ corr (fun x => ↑(g x)) u := by
    have hs : eps ((A+1)*t^b) ≤ eps (A*t^b) / 2 := by
      rw [Nat.succ_mul,show eps (A*t^b)/2 = eps (A*t^b+1) by rw [eps,eps,pow_succ,div_div]]
      exact eps_le (Nat.add_le_add_left (Nat.one_le_pow b t (by omega)) _)
    obtain ⟨u,hb,hd,hc⟩ := hP hp hg (hs.trans hm)
    exact ⟨u,⟨hb,hd⟩,hc⟩
  have hc (g : ZMod p → ℂ) (h : R g) : R (fun x => conj (g x)) :=
    ⟨Block.conj h.1, fun x => by rw [Complex.norm_conj]; exact h.2 x⟩
  obtain ⟨g,⟨hg,hb⟩,hc⟩ := real_reduction 4 hr hc hf hu
  exact ⟨g,hg,hb,hc⟩

theorem dyadic_rate (h : PrimeRate b e) : Dyadic b e := by
  obtain ⟨A,hA,h⟩ := h 12 (by decide)
  let C := 2*A+18
  refine ⟨C,by unfold C;omega,?_⟩
  intro t ht N _ f hf hu
  obtain ⟨P,hP⟩ := h t ht
  let n := t^b
  have hn : 1 ≤ n := Nat.one_le_pow b t (by omega)
  let T := fun p (g : ZMod p → ℂ) => ∀ hp : NeZero p, @Block p hp (A*t^e) (A*n) g
  have hp : Nil.PrimeBound 4 T P (eps n / 2048) (eps (A*n)) := by
    intro p _ hpr hge g hg hδ
    let _ : Fact p.Prime := ⟨hpr⟩
    have hsmall : eps (12*n) ≤ eps n / 2048 := by
      have he : eps (n+11) = eps n / 2048 := by
        rw [eps,eps,pow_add,div_div]
        norm_num
      exact (eps_le (show n+11 ≤ 12*n by omega)).trans_eq he
    obtain ⟨u,hu,hb,hc⟩ := hP hge hg (hsmall.trans hδ)
    exact ⟨u,fun _ => @hu,hb,hc⟩
  let R := Orbit (N := N) (C*t^e) (A*n+7)
  have hdim : A*t^e ≤ C*t^e := Nat.mul_le_mul_right _ (by unfold C; omega)
  have hsmall (hl : N < 16) (a : ZMod N) : R (chi a) :=
    small_orbit hl (Nat.mul_pos (by unfold C;omega) (Nat.one_le_pow _ _ (by omega))) (by omega) a
  have hpull (p : ℕ) (hpr : Nat.Prime p) (_ : P ≤ p) (_ : 8*N ≤ p)
      (u : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ)
      (hg : T p g) (hb : Bdd g) : R (pullTest u m.val g) := by
    let _ : NeZero p := ⟨hpr.ne_zero⟩
    exact Block.orbit (Block.mono (hg inferInstance) hdim
      (show A*n ≤ A*n+5 by omega)) hb u m
  obtain ⟨g,hg,_,hc⟩ := Nil.transfer (by decide) hp R hsmall hpull hf hu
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

#print axioms complex_rate
#print axioms dyadic_rate
end Cyclic.Orders.NearFour
end
