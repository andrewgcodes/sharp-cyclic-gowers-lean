import OrdersPinGain

/-! Isolate the remaining geometric and arithmetic data. A candidate
is only required to supply chains at the original atoms. There is no
hypothesis on any other Fourier coefficient or on a lower norm. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

open Gowers
open Cyclic.Orders.Flag (avg X der)
open Sharp (eps)
variable {p n m : ℕ} [Fact (Nat.Prime p)]

def Ready (n d j : ℕ) (E : X p 3 → Prop) (ξ : X p 3 → ZMod p) : Prop :=
  ∃ (I G : Type) (_ : Fintype I) (_ : AddCommGroup G)
    (μ : X p 3 → Law I) (S : X p 3 → I → Finset (ZMod p))
    (x : X p 3 → I → ZMod p → G) (V : X p 3 → I → ZMod p → ℂ)
    (D : X p 3 → I → Prop),
    (eps n ≤ 𝔼 h, (μ h).probability (D h)) ∧
    (∀ h i, 0 < (μ h).mass i → D h i → E h ∧
      Chain (S h i) (x h i) (V h i) (ξ h) (2^n) (eps n) (eps (18*n))) ∧
    ∀ b, ∃ g : X p 4 → ℂ, Observes d j g ∧
      (𝔼 u, ‖test (integrate μ (readings S x V)) b u - g u‖) ≤ eps (18*n)

lemma half (n : ℕ) : eps (n+1) = eps n/2 := by rw [eps,eps,pow_succ,div_div]

lemma tolerance (hn : 1 ≤ n) :
    eps (15*n) ≤ eps n ^ 10 / (2^n)^4 - 4*eps (18*n) := by
  have h : eps n ^ 10 / (2^n)^4 = eps (14*n) := by
    rw [← eps_pow,eps,eps,div_div,← pow_mul,← pow_add]
    ring_nf
  rw [h]
  have h₁ := eps_le (show 14*n+1 ≤ 15*n by omega)
  have h₂ := eps_le (show 14*n+1+1+1 ≤ 18*n by omega)
  rw [half] at h₁
  rw [half,half,half] at h₂
  linarith

theorem Ready.pairing {d j : ℕ} {E : X p 3 → Prop} {ξ : X p 3 → ZMod p}
    {f : ZMod p → ℝ} (h : Ready n d j E ξ) (hm : m ≤ n) (hn : 1 ≤ n)
    (hf : Glue.unit f) (ht : Triple m f E ξ) :
    ∃ g : X p 4 → ℂ, Observes d j g ∧
      eps (18*n) ≤ ‖𝔼 a, avg (fun x => (f x:ℂ)) a * g a‖ := by
  obtain ⟨I,G,_,_,μ,S,x,V,D,hD,hc,hg⟩ := h
  let f' := fun a => (f a:ℂ)
  have hB : Bdd f' := fun a => by simpa [f'] using hf a
  have hm' (a : X p 3) : der f' a = fun y => (faceFn f a y : ℂ) := by
    funext y
    simp only [der,Flag.corner,f',twist_real,faceFn,Complex.ofReal_prod]
  obtain ⟨b,hb⟩ := gain μ S x V f' ξ D hD (eps_pos n).le (by positivity : 0 < (2:ℝ)^n)
    (eps_pos n).le (eps_pos (18*n)).le (eps_pos (15*n)).le (tolerance hn) (by
      intro a i hi ha
      obtain ⟨he,hchain⟩ := hc a i hi ha
      refine ⟨?_,hchain⟩
      rw [hm']
      exact (eps_le hm).trans (ht.heavy a he))
  obtain ⟨g,hobs,hg⟩ := hg b
  refine ⟨g,hobs,le_trans ?_ (taper hB _ _ hb hg)⟩
  rw [← Ordered.eps_add',← Ordered.eps_add']
  have h₁ := eps_le (show n+(n+15*n)+1 ≤ 18*n by omega)
  rw [half] at h₁
  linarith

def Certificate : Prop :=
  ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {f : ZMod p → ℝ} {E : X p 3 → Prop} {ξ : X p 3 → ZMod p},
      Glue.unit f → Triple n f E ξ → Ready (A*n) (B*n^3) (B*n) E ξ

theorem Certificate.test (H : Certificate) : TripleTest := by
  obtain ⟨A,B,hA,hB,H⟩ := H
  let C := 18*A+B
  refine ⟨C,by unfold C;omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H n hn
  refine ⟨P,?_⟩
  intro p _ hp f E ξ hf hE
  have h := hP hp hf hE
  obtain ⟨g,ho,hg⟩ := h.pairing (Nat.le_mul_of_pos_left n hA)
    (Nat.mul_pos hA (by omega)) hf hE
  have hle : B ≤ C := Nat.le_add_left ..
  refine ⟨g,⟨ho.1,fun a b => Block.mono (g:=fun x => g (fun i => a i + (commonSlope 4*x+b))) (k:=4)
    (D:=B*n^3) (n:=B*n) (ho.2 a b)
    (Nat.mul_le_mul_right _ hle) (Nat.mul_le_mul_right _ hle)⟩,(eps_le ?_).trans hg⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right n (Nat.le_add_right ..)

theorem Certificate.combined (H : Certificate) : Goal.Combined 5 :=
  combined_five_of_test H.test

#print axioms Ready.pairing
#print axioms Certificate.combined
end Cyclic.Orders.Joint.Pin
end
