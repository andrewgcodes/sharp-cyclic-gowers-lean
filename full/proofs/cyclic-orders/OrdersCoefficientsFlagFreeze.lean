import OrdersCoefficientsFlagReturn
import OrdersCoefficientsFlagBox

/-! The input packet and the masks may both spread their fourth mass
over many frequencies. No bound on either cardinality is used. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p r n m L : ℕ} [NeZero p]

variable {I : Type} [Fintype I] [Nonempty I] {j l : ℕ} {f : ZMod p → ℂ}
  {E : X p r → Prop} {Γ : X p r → ZMod p}
  {P S : Finset (ZMod p)} {Q : I → Word r → ZMod p → ℂ}

namespace Shift

def family (f : ZMod p → ℂ) (Q : I → Word r → ZMod p → ℂ)
    (i : I) (c : ZMod p) := fun z => pair f (Q i z) c

omit [Fintype I] [Nonempty I] [NeZero p] in
theorem family_bdd (hf : Bdd f) (hQ : ∀ i z, Bdd (Q i z)) (i : I) (c : ZMod p)
    (z : Word r) : Bdd (family f Q i c z) := by
  intro x
  rw [family,pair,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hQ _ _ _)

theorem freeze (u : X p r → ZMod p) (he : eps n ≤ Cube.pr E)
    (hP : ∀ h, E h → eps j ≤ ∑ ξ ∈ P, ‖hat (der f h) (Γ h + u h + ξ)‖^4)
    (hS : ∀ h, E h → eps l ≤ 𝔼 i : I, ∑ ν ∈ S, ‖hat (corner (Q i) h) (Γ h + ν)‖^4) :
    ∃ (i : I) (c : ZMod p), eps (n+(j+l)) ≤
      𝔼 h, ∑ σ ∈ P-S, ‖hat (corner (family f Q i c) h) (u h + σ)‖^4 := by
  let M := fun (i : I) c h =>
    ∑ σ ∈ P-S, ‖hat (corner (family f Q i c) h) (u h + σ)‖^4
  have h₀ : eps (n+(j+l)) ≤ 𝔼 h, 𝔼 i : I, 𝔼 c, M i c h := by
    rw [Return.eps_add,Return.eps_add]
    refine (mul_le_mul_of_nonneg_right he (mul_nonneg (eps_pos _).le (eps_pos _).le)).trans ?_
    rw [pr_expect,expect_mul]
    refine expect_le_expect fun h _ => ?_
    by_cases hh : E h
    · rw [if_pos hh,one_mul]
      apply le_trans (mul_le_mul (hP h hh) (hS h hh) (eps_pos _).le
        ((eps_pos _).le.trans (hP h hh)))
      rw [mul_expect]
      refine expect_le_expect fun i _ => ?_
      have ht (c : ZMod p) : corner (family f Q i c) h = pair (der f h) (corner (Q i) h) c :=
        translated f (Q i) c h
      simp only [M,ht]
      exact packets (der f h) (corner (Q i) h) P S (Γ h) (u h)
    rw [if_neg hh,zero_mul]
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => sum_nonneg fun _ _ =>
      pow_nonneg (norm_nonneg _) _
  rw [expect_comm] at h₀
  obtain ⟨i,_,hi⟩ := exists_le_of_le_expect univ_nonempty h₀
  rw [expect_comm] at hi
  obtain ⟨c,_,hc⟩ := exists_le_of_le_expect univ_nonempty hi
  exact ⟨i,c,hc⟩

end Shift

theorem packet_fourth (hr : 1 ≤ r) (hf : Bdd f) (hQ : ∀ i z, Bdd (Q i z))
    (b : Fin r → X p r → ZMod p) (hb : ∀ i h a, b i (Function.update h i a) = b i h)
    (he : eps n ≤ Cube.pr E)
    (hP : ∀ h, E h → eps j ≤ ∑ ξ ∈ P, ‖hat (der f h) (Γ h + (∑ i, b i h) + ξ)‖^4)
    (hS : ∀ h, E h → eps l ≤ 𝔼 i : I, ∑ ν ∈ S, ‖hat (corner (Q i) h) (Γ h + ν)‖^4)
    {a : ℕ} {U : Fin m → ZMod p} {w : ZMod p → ℝ}
    (hw : Kernel U a L w) (hbox : ∀ ξ ∈ P-S, InBox U a ξ) :
    ∃ (i : I) (c : ZMod p), eps ((n+(j+l)+1)*2^r) ≤
      𝔼 h : X p r, ∑ ξ ∈ univ.filter (InBox U L),
        ‖hat (der (fun x => f x * conj (Q i univ (x+c))) h) ξ‖^4 := by
  obtain ⟨i,c,hc⟩ := Shift.freeze (fun h => ∑ i, b i h) he hP hS
  refine ⟨i,c,?_⟩
  apply le_trans _ (mixed_fourth hr (Shift.family f Q i c) (Shift.family_bdd hf hQ i c)
    b hb hw hbox)
  rw [eps_pow,Return.eps_add,show eps 1 = (1:ℝ)/2 by simp [eps],mul_one_div]
  exact pow_le_pow_left₀ (half_pos (eps_pos _)).le (div_le_div_of_nonneg_right hc (by norm_num)) _

#print axioms packet_fourth
end Cyclic.Orders.Flag
end
