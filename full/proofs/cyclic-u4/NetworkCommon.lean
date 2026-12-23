import NetworkCommonPair

/-! # One common input (Section 7.3)

All output rows use the same input from a single member of the palette.
The exponent in the mass and tag estimates is independent of the coefficient
size parameter. No norm or finite dimension assumption is made on V. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
variable {A : Finset V} {e : ℕ} {K : ℝ}

namespace Common

lemma fixed_partner (E : H × H → Prop) (hE : num E ≤ size H ^ 2 / 20) :
    ∃ b, 1/2 ≤ pr (fun a => ¬ E (a,b)) := by
  have hp : pr E ≤ 1/20 := by
    rw [Cube.pr_le,size_prod,← sq]
    linarith
  have h : 1/2 < pr (fun p => ¬ E p) := by rw [Cube.pr_not]; linarith
  rw [Cube.pr_pair_rev (fun a b => ¬ E (a,b))] at h
  by_contra! h'
  exact h.not_ge (Law.avg_of_le _ (fun b _ => (h' b).le))

theorem fixed_label (hk : 2 ≤ K) (B : H → H → V) (F : Finset (H → V))
    (hF : len F ≤ K)
    (hrow : ∀ a b, ∃ p ∈ F, len (values (B a + B b - B (a+b) - p)) ≤ K)
    (E : H × H → Prop) (hE : num E ≤ size H ^ 2 / 20) :
    ∃ b, ∃ p ∈ F, ∃ S : H → Prop, size H / K^2 ≤ num S ∧
      ∀ a, S a → ¬ E (a,b) ∧ len (values (B a + B b - B (a+b) - p)) ≤ K := by
  obtain ⟨b,hb⟩ := fixed_partner E hE
  let P := fun p a => ¬ E (a,b) ∧ len (values (B a + B b - B (a+b) - p)) ≤ K
  have h : 1/2 ≤ pr (fun a => ∃ p ∈ F, P p a) := by
    apply hb.trans
    apply Cube.pr_mono
    intro a ha
    obtain ⟨p,hp,h⟩ := hrow a b
    exact ⟨p,hp,ha,h⟩
  have hK : 0 < K := by linarith
  obtain ⟨p,hp,hs⟩ := Cube.pr_claim F P hK hF (by norm_num) h
  refine ⟨b,p,hp,P p,?_,fun _ ha => ha⟩
  rw [Cube.le_pr,one_div,inv_mul_eq_div] at hs
  exact (div_le_div_of_nonneg_left (size_nonneg H) (by positivity : 0 < 2*K)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hk hK.le)).trans hs

#print axioms fixed_label

end Common

open Common

/-- Uniform dimensions d and e can be obtained by zero padding. The common
input retains its original small joint defect and hence has small doubling.
The error list and column alphabet are fixed before choosing a row. -/
theorem common_input [Module ℚ V] (hn : 2 ≤ n) (hk : 2 ≤ K) (hd : d ≤ n) (he : e ≤ n)
    (B : H → H → V) (F : Finset (H → V)) (A : Finset V)
    (ha : A.card ≤ 2^n) (hb : ∀ a x, B a x ∈ A) (hF : len F ≤ K)
    (hrow : ∀ a b, ∃ p ∈ F, len (values (B a + B b - B (a+b) - p)) ≤ K)
    (hB : ∀ a, ∃ (U : Fin d → V) (b : H → Vec d) (t : H → V),
      (∀ x, Small (2^n) (b x)) ∧ len (values t) ≤ K ∧ ∀ x, B a x = ev U (b x) + t x)
    (hf : ∀ p ∈ F, ∃ (G : Fin e → V) (f : H → Vec e) (t : H → V),
      (∀ x, Small (2^n) (f x)) ∧ len (values t) ≤ K ∧ len (defects f) ≤ K ∧
        ∀ x, p x = ev G (f x) + t x) :
    ∃ (S : H → Prop) (T : H → Vec e) (k : ℕ) (W : Fin k → V) (L : Finset V),
      size H / K^2 ≤ num S ∧ (∀ x, Small (2^n) (T x)) ∧ len (defects T) ≤ K ∧
      len (values T + values T) ≤ len (values T) * K ∧
      k ≤ n^673 ∧ L.card ≤ 2^(n^17) ∧
      ∀ a, S a → ∃ (P : Fin e → V) (u w : H → V), (∀ j, P j ∈ L) ∧
        len (values u) ≤ K^5 ∧ ∀ x, Box (2^(n^673)) W (w x) ∧
          B a x = ev P (T x) + w x + u x := by
  choose U b t ht using hB
  obtain ⟨k,W,E,hk',hE,hg⟩ := global_good hn hd ha U
  obtain ⟨b₀,p,hp,S,hs,hsp⟩ := fixed_label hk B F hF hrow E hE
  obtain ⟨G,f,z,hf',hz,hdef,heq⟩ := hf p hp
  refine ⟨S,f,k,W,columns A n,hs,hf',hdef,doubling hdef,hk',columns_bound ha hn,?_⟩
  intro a ha'
  obtain ⟨h₀,h₁⟩ := hsp a ha'
  have hcoords (i : H) : Coords n K (B i) (U i) (b i) (t i) := ht i
  have hp' : Coords n K p G f z := ⟨hf',hz,heq⟩
  exact one_pair hn he (hg a b₀ h₀) (hb a) (hb b₀) (hb (a+b₀))
    (hcoords a) (hcoords b₀) (hcoords (a+b₀)) hp' h₁

#print axioms common_input

end Cyclic.Network
end
