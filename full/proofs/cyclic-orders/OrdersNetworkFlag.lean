import OrdersNetworkFlagPair
import OrdersCoefficientsFlagBox

/-! Simultaneous smoothing and the final abelian pairing. The chosen
kernel can be asymmetric, and we need largeness only on P and P−P. -/

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]

open NearFour.Exact

theorem smooth_all (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p n : ℕ} [NeZero p], 1 ≤ n →
      ∀ {f : ZMod p → ℂ}, Bdd f → ∀ P : Finset (ZMod p),
      eps n ≤ (𝔼 h : X p r, ∑ ξ ∈ P, ‖hat (der f h) ξ‖^4) →
      ∀ w : ZMod p → ℝ, (∀ x, 0 ≤ w x) → (𝔼 x, w x) = 1 →
      (∀ ξ ∈ P-P, 1/2 ≤ ‖𝔼 y, (w y:ℂ)*chi ξ y‖) →
      (∀ ξ ∈ P, 1/2 ≤ ‖𝔼 y, (w y:ℂ)*chi ξ y‖) →
      eps (C*n) ≤ 𝔼 h : X p (r+1), ‖blur w (avg f) h‖^2 :=
  by
    refine ⟨BoxSmooth.cost r,BoxSmooth.cost_pos r,?_⟩
    intro p n _ hn f hf P hP w hw hm hl hu
    exact BoxSmooth.dyadic r hn hf P hP w hw hm hl hu

theorem smooth_pairing (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p n : ℕ} [NeZero p], 1 ≤ n →
      ∀ {f : ZMod p → ℂ}, Bdd f → ∀ P : Finset (ZMod p),
      eps n ≤ (𝔼 h : X p r, ∑ ξ ∈ P, ‖hat (der f h) ξ‖^4) →
      ∀ w : ZMod p → ℝ, (∀ x, 0 ≤ w x) → (𝔼 x, w x) = 1 →
      (∀ ξ ∈ P-P, 1/2 ≤ ‖𝔼 y, (w y:ℂ)*chi ξ y‖) →
      (∀ ξ ∈ P, 1/2 ≤ ‖𝔼 y, (w y:ℂ)*chi ξ y‖) →
      ∃ c : X p (r+1), eps (C*n) ≤ ‖𝔼 h, avg f h * conj (blur w (avg f) (h+c))‖ := by
  obtain ⟨C,hC,h⟩ := smooth_all r
  refine ⟨C,hC,?_⟩
  intro p n _ hn f hf P hP w hw hm hl hu
  obtain ⟨c,hc⟩ := BoxSmooth.select_shift (r:=r+1) (w:=fun _ => w) ⟨fun _ => hw,fun _ => hm⟩ (avg f)
  exact ⟨c,(h hn hf P hP w hw hm hl hu).trans hc⟩

theorem smooth_box (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p n L d j : ℕ} [NeZero p] {f : ZMod p → ℂ}
      {U : Fin d → ZMod p} {w : ZMod p → ℝ}, 1 ≤ n → Bdd f →
      eps n ≤ (𝔼 h : X p r, ∑ ξ ∈ univ.filter (InBox U j), ‖hat (der f h) ξ‖^4) →
      Kernel U (j+1) L w →
      ∃ c : X p (r+1), eps (C*n) ≤ ‖𝔼 h, avg f h * conj (blur w (avg f) (h+c))‖ := by
  obtain ⟨C,hC,h⟩ := smooth_pairing r
  refine ⟨C,hC,?_⟩
  intro p n L d j _ f U w hn hf hP hw
  have hh (ξ) (hξ : InBox U (j+1) ξ) : 1/2 ≤ ‖𝔼 y, (w y:ℂ) * chi ξ y‖ :=
    (hw.high ξ hξ).trans (Complex.re_le_norm _)
  apply h hn hf _ hP w (fun x => (hw.pos x).le) hw.mean
  · intro ξ hξ
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hξ
    exact hh _ (box_sub (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  · exact fun _ hξ => hh _ (box_mono (mem_filter.mp hξ).2 (Nat.le_succ _))

#print axioms smooth_all
#print axioms smooth_pairing
#print axioms smooth_box

end Cyclic.Orders.Flag
end
