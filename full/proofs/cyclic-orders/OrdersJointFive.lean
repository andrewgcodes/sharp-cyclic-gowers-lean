import OrdersJointDiagonal
import OrdersJointSpectrum

/-! Reduction for the fifth norm. The remaining input starts
on an already selected triple graph and only asks for the
correlation against the fourth derivative. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false

open Gowers.Glue (unit X)
open Cyclic.Orders.Flag (avg)

structure Triple {p : ℕ} [NeZero p] (n : ℕ) (f : ZMod p → ℝ)
    (E : X p 3 → Prop) (ξ : X p 3 → ZMod p) : Prop where
  popular : eps n ≤ Cube.pr E
  lines : ∀ i, Spectrum.Lines E ξ i
  heavy : ∀ a, E a → eps n ≤ freqMass f a (ξ a)

def TripleTest : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ}
      {E : X p 3 → Prop} {ξ : X p 3 → ZMod p},
      unit f → Triple n f E ξ → ∃ g : X p 4 → ℂ,
        Observes (C*n^3) (C*n) g ∧ eps (C*n) ≤ ‖𝔼 h, avg (fun x => (f x:ℂ)) h * g h‖

theorem triple {p n : ℕ} [NeZero p] (hn : 1 ≤ n) {f : ZMod p → ℝ} (hf : unit f)
    (hu : eps n ≤ U 5 (fun x => (f x:ℂ))) :
    ∃ E ξ, Triple (Spectrum.cost 2*n) f E ξ := by
  obtain ⟨E,ξ,he,hs,hm⟩ := Spectrum.select 2 hf hn hu
  exact ⟨E,ξ,he,hs,hm⟩

theorem prime_five_of_test (h : TripleTest) : Prime 4 := by
  obtain ⟨C,hC,H⟩ := h
  intro A hA
  let B := Spectrum.cost 2 * (A+1)
  have hB : 1 ≤ B := Nat.mul_pos (by unfold Spectrum.cost; positivity) (by omega)
  let j := copiesDiag 4
  let F := j*(C*B^3)+C*B+j+C*B*j
  have hF : 1 ≤ F := by
    have := Nat.mul_pos hC hB
    unfold F
    omega
  obtain ⟨D,hD,h₄⟩ := prime_four F hF
  let M := D+F
  refine ⟨M+M+1,by omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H (B*n) (hn.trans (Nat.le_mul_of_pos_left n hB))
  obtain ⟨R,hR⟩ := h₄ n hn
  refine ⟨max 5 (max P R),?_⟩
  intro p _ hp f hf hu
  obtain ⟨h5,hpr⟩ := max_le_iff.mp hp
  let T := fun g : ZMod p → ℂ => Block 4 ((M+M+1)*n^3) ((M+M+1)*n) g ∧ Bdd g
  have hr (u : ZMod p → ℝ) (hb : unit u)
      (hh : eps (A*n)/2 ≤ U 5 (fun x => (u x:ℂ))) :
      ∃ g, T g ∧ eps ((M+M+1)*n) ≤ corr (fun x => (u x:ℂ)) g := by
    have hδ : eps ((A+1)*n) ≤ eps (A*n)/2 := by
      rw [Nat.succ_mul,show eps (A*n)/2 = eps (A*n+1) by rw [eps,eps,pow_succ,div_div]]
      exact eps_le (by omega)
    obtain ⟨E,ξ,hE⟩ := triple (Nat.mul_pos (Nat.succ_pos A) (by omega) : 1 ≤ (A+1)*n) hb (hδ.trans hh)
    rw [← Nat.mul_assoc] at hE
    obtain ⟨g,hg,hβ⟩ := hP (le_of_max_le_left hpr) hb hE
    have hub : Bdd (fun x => (u x:ℂ)) := fun x => by simpa using hb x
    obtain ⟨W,hW,hbW,hU⟩ := diagonal (by decide : 1 ≤ 4) h5 hub hg hβ
    have he : C*(B*n)*j ≤ F*n := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    obtain ⟨v,hv,hbv,hc⟩ := hR (le_of_max_le_right hpr) (bounded_mul hub hbW)
      ((eps_le he).trans hU)
    have hdM : D ≤ M := Nat.le_add_right ..
    have hfM : F ≤ M := Nat.le_add_left ..
    have ho : Block 4 (M*n^3) (M*n) W := by
      apply Block.mono hW
      · rw [mul_pow,← Nat.mul_assoc C,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ((show j*(C*B^3) ≤ F by unfold F;omega).trans hfM)
      rw [← Nat.mul_assoc C]
      have h₀ : C*B+j ≤ M := (show C*B+j ≤ F by unfold F;omega).trans hfM
      apply le_trans _ (Nat.mul_le_mul_right n h₀)
      rw [Nat.add_mul]
      exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ (by omega))
    have hv' : Block 4 (M*n^3) (M*n) v :=
      Block.mono (Block.relax hv (by decide : 3 ≤ 4))
        (Nat.mul_le_mul hdM (Nat.pow_le_pow_right (by omega) (by decide)))
        (Nat.mul_le_mul_right _ hdM)
    refine ⟨_,⟨Block.mono (Block.mul ho hv' hbW hbv) ?_ ?_,bounded_mul hbW hbv⟩,?_⟩
    · rw [← Nat.add_mul];exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · rw [Nat.add_mul (M+M) 1,one_mul,Nat.add_mul M M];omega
    apply (eps_le (Nat.mul_le_mul_right _ (by omega : D ≤ M+M+1))).trans
    simpa only [corr,mul_assoc] using hc
  have hc (g : ZMod p → ℂ) (hg : T g) : T (fun x => conj (g x)) :=
    ⟨Block.conj hg.1,fun x => by rw [Complex.norm_conj]; exact hg.2 _⟩
  obtain ⟨g,⟨hg,hb⟩,he⟩ := real_reduction 5 hr hc hf hu
  exact ⟨g,hg,hb,he⟩

theorem combined_five_of_test (h : TripleTest) : Goal.Combined 5 :=
  ((prime_five_of_test h).dyadic (by decide)).combined

#print axioms triple
#print axioms prime_five_of_test
#print axioms combined_five_of_test
end Cyclic.Orders.Joint
end
