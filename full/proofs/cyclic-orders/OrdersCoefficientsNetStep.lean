import OrdersCoefficientsNetBasis

/-! Forward substitution with a separate residual subspace for each
subset sum. Only a basis at each offset incurs any new metric loss. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Net
open Finset Network
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup H]
variable {n t d k M N D L : ℕ} {P : Fin k → V} {S T : Submodule ℚ V} {x y : V}
variable {A : Finset V} {R : Rel H d} {U : H → Fin d → V} {B : Balls V}
variable {J C : Finset H}

lemma test_row (h : Valid B t (2^n) U A R) {s u r b : H} (e : s = u + r)
    (hb : b ∈ J) (hk : Keeps n U P (edges r J C)) (hd : D ≤ M)
    (hc : ∀ b' ∈ C, ∀ c ∈ occ R (u+b'), Rep S M P (D • ev (U (u+b')) c))
    (c : Vec d) (ht : c ∈ tests R (s+b,u) C) :
    ∃ x, B.near t x ∧ ∀ T : Submodule ℚ V, x ∈ T →
      Rep (S ⊔ T) (M+M*2^n) P (D • ev (U (s+b)) c) := by
  obtain ⟨b',hb',hr⟩ := ht
  obtain ⟨_,_,a,v,y,ha,hv,hy,he⟩ := batch_near h hr
  have hw := hk y (edges_mem e hb hb' hy) v hv
  obtain ⟨z,hz,hmem⟩ := hc b' hb' a ha
  refine ⟨_,he,fun T hx => ⟨_,(hz.add (hw.scale hd)).neg,?_⟩⟩
  have hT := T.toAddSubmonoid.nsmul_mem hx D
  have hs := (S ⊔ T : Submodule ℚ V).sub_mem (Submodule.mem_sup_right hT)
    (Submodule.mem_sup_left hmem)
  simp only [smul_add] at hs
  convert hs using 1
  abel

lemma vertex (h : Valid B t (2^n) U A R) (hB : Short.Lift.Stable B)
    (hn : 2 ≤ n) (hd : d ≤ n) {s u r b : H} (e : s = u + r)
    (hb : b ∈ J) (hk : Keeps n U P (edges r J C)) (hD : D ≤ M)
    (hc : ∀ b' ∈ C, ∀ c ∈ occ R (u+b'), Rep S M P (D • ev (U (u+b')) c))
    (hs : Complete R (s+b,u) C) :
    ∃ (T : Submodule ℚ V) (l : ℕ), Charged B (n*t) T ∧ 0 < l ∧ l ≤ 2^(n^5) ∧
      ∀ c ∈ occ R (s+b), Rep (S ⊔ T) (n * (2^(n^5)*(M+M*2^n))) P
        ((l*D) • ev (U (s+b)) c) := by
  have ht : ∀ c ∈ tests R (s+b,u) C, Small (2^n) c := by
    rintro c ⟨_,_,hh⟩
    exact (batch_near h hh).1
  obtain ⟨j,hj,g,l,hg,hl,hl',hre⟩ := Short.common_minor _ hn hd ht
  choose x hx hw using fun i => test_row h e hb hk hD hc _ (hg i)
  let T := Submodule.span ℚ (Set.range x)
  refine ⟨T,l,fun y hy => B.mono (Nat.mul_le_mul_right _ (hj.trans hd))
    (charged_span B hB x hx y hy),hl,hl',?_⟩
  intro c hocc
  obtain ⟨a,ha,he⟩ := hre c (occurs h hocc).1 (hs (mem_hull hocc))
  rw [mul_comm l D,mul_smul,reconstruct _ a g c he,smul_sum]
  simp only [smul_comm D]
  exact Rep.combo a ha (fun i => D • ev (U (s+b)) (g i))
    (fun i => hw i T (Submodule.subset_span (Set.mem_range_self _))) (hj.trans hd)

def Layer (B : Balls V) (q : ℕ) (U : H → Fin d → V) (P : Fin k → V) (R : Rel H d)
    (u : H) (J : Finset H) (M : ℕ) : Prop :=
  ∃ (S : Submodule ℚ V) (D : ℕ), Charged B q S ∧ 0 < D ∧ D ≤ M ∧
    ∀ b ∈ J, ∀ c ∈ occ R (u+b), Rep S M P (D • ev (U (u+b)) c)

lemma zero (h : Valid B t (2^n) U A R) (hk : Keeps n U P J) :
    Layer B 0 U P R 0 J (cost n 0) := by
  simp only [cost,pow_zero,one_mul]
  refine ⟨⊥,1,?_,by decide,one_le_pow₀ (by decide),?_⟩
  · intro x hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    exact B.zero _
  intro b hb c hc
  rw [zero_add] at hc
  rw [zero_add,one_smul]
  exact ⟨_,hk b hb c (occurs h hc).1,by rw [sub_self]; exact Submodule.zero_mem _⟩

theorem step (h : Valid B t (2^n) U A R) (hB : Short.Lift.Stable B)
    (hn : 2 ≤ n) (hd : d ≤ n) {s u r : H} (e : s = u+r) (hJ : J.card ≤ width n)
    (hk : Keeps n U P (edges r J C)) (hs : ∀ b ∈ J, Complete R (s+b,u) C)
    (hc : Layer B N U P R u C M) :
    Layer B (N + width n * (n*t)) U P R s J (growth n * M) := by
  obtain ⟨S,D,hS,hD,hD',hc⟩ := hc
  choose T l hT hl hl' hw using fun b : ↥J => vertex h hB hn hd e b.property hk hD' hc
    (hs _ b.property)
  have h₂ : (univ : Finset ↥J).card ≤ width n := by
    rw [card_univ,Fintype.card_coe]; exact hJ
  have hp : 0 < 2^(n^5) := by positivity
  have h₃ := prod_bound univ l hp hl' h₂
  refine ⟨S ⊔ univ.sup T,(∏ b, l b)*D,?_,Nat.mul_pos (prod_pos (fun b _ => hl b)) hD,?_,?_⟩
  · exact charged_sum hS (fun z hz => B.mono (Nat.mul_le_mul_right _ h₂)
      (charged_sup B T univ hT z hz))
  · rw [growth,mul_assoc]
    apply Nat.mul_le_mul h₃
    exact hD'.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega)
      (Nat.mul_pos hp (by positivity))))
  intro b hb c hocc
  let b' : ↥J := ⟨b,hb⟩
  have h₄ := prod_bound (univ.erase b') l hp hl' ((card_le_card (erase_subset _ _)).trans h₂)
  have hh := (hw b' c hocc).scale h₄
  rw [← mul_smul,← mul_assoc _ (l b') D,mul_comm _ (l b'),mul_prod_erase _ _ (mem_univ b')] at hh
  exact hh.mono (sup_le_sup_left (le_sup (f := T) (mem_univ b')) _)
    (le_of_eq (by unfold growth; ring))

#print axioms vertex
#print axioms step
end Cyclic.Orders.Coefficients.Net
end
