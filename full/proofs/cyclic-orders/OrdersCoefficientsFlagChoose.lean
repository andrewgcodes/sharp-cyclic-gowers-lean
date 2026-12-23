import OrdersCoefficientsFlagFreeze
import OrdersFibreExactFour

/-! An actual heavy frequency can be used without controlling any
of the other frequencies in its progression. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p r n m L : ℕ} [NeZero p]

variable {I : Type} [Fintype I] [Nonempty I] {d : ℕ} {f : ZMod p → ℂ}
  {E : X p r → Prop} {Γ ξ : X p r → ZMod p} {S : Finset (ZMod p)}
  {V : Fin d → ZMod p} {U : Fin m → ZMod p} {Q : I → Word r → ZMod p → ℂ}

theorem choose_fourth (hr : 1 ≤ r) (hn : 2 ≤ n) (hd : d+m ≤ 2^n)
    (hf : Bdd f) (hQ : ∀ i z, Bdd (Q i z))
    (b : Fin r → X p r → ZMod p) (hb : ∀ i h a, b i (Function.update h i a) = b i h)
    (he : eps n ≤ Cube.pr E)
    (hV : ∀ h, E h → eps n ≤ ‖hat (der f h) (ξ h)‖ ∧
      InBox V n (ξ h - (Γ h + ∑ i, b i h)))
    (hS : ∀ h, E h → eps n ≤ 𝔼 i : I, ∑ ν ∈ S, ‖hat (corner (Q i) h) (Γ h + ν)‖^4)
    (hU : ∀ ν ∈ S, InBox U n ν) :
    ∃ (i : I) (c : ZMod p), eps (7*2^r*n) ≤
      𝔼 h : X p r, ∑ a ∈ univ.filter (InBox (Fin.append V U) (25*n)),
        ‖hat (der (fun x => f x * conj (Q i univ (x+c))) h) a‖^4 := by
  let P := univ.filter (InBox V n)
  have hP (h) (hh : E h) : eps (4*n) ≤
      ∑ a ∈ P, ‖hat (der f h) (Γ h + (∑ i, b i h) + a)‖^4 := by
    obtain ⟨hh₁,hh₂⟩ := hV h hh
    rw [Nat.mul_comm 4 n,eps_pow]
    have hm : ξ h - (Γ h + ∑ i, b i h) ∈ P := mem_filter.mpr ⟨mem_univ _,hh₂⟩
    apply le_trans _ (single_le_sum (f := fun a => ‖hat (der f h) (Γ h + (∑ i, b i h) + a)‖^4)
      (fun _ _ => by positivity) hm)
    rw [add_sub_cancel]
    exact pow_le_pow_left₀ (eps_pos _).le hh₁ _
  have hw := ProductKernel.good_kernel hn hd (Fin.append V U)
  have hB := box_difference (P := P) (U := V) (fun _ hz => (mem_filter.mp hz).2) hU
  obtain ⟨i,c,h⟩ := packet_fourth hr hf hQ b hb he hP hS hw hB
  refine ⟨i,c,(eps_le ?_).trans h⟩
  rw [mul_right_comm 7 _ n]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms choose_fourth
end Cyclic.Orders.Flag
end
