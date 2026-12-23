import OrdersLayersProject
import OrdersLayersTerminal
import OrdersDenomFillingBridge

/-! Apply global integration in the lifted space, then project back
using sparse filling at the single support length fixed in advance.
All dependence on the prime is through the two lower thresholds. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Moves
open Finset Moments Coefficients Denom.Exact
open scoped Classical
set_option autoImplicit false
variable {k p a b A F G D t L : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]

def Integrated (k a b G F : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (B : Balls V), Short.Lift.Stable B →
    ∀ {D : ℕ} (R : Params k (Domain p a b) → V), (Cube.values R).card ≤ 2^n →
    (∀ i c y, B.near D (R (grow i c y) - R c - R (tail i c y))) →
    (∀ (σ : Equiv.Perm (Fin k)) c, B.near D (R (c.1 ∘ σ,c.2) - R c)) →
    ∃ (T : Domain p a b → V) (d : ℕ) (U : Fin d → V), d ≤ n^G ∧
      (Cube.values T).card ≤ 2^(n^G) ∧ (∀ i, Uses (n^G) (Cube.values R) (U i)) ∧
      (∀ x, Uses (n^G) (Cube.values R) (T x)) ∧
      ∀ c, Thick B ((n^G+1)*D+(n^G+1+2)^F*D) (IBox (n^G) U)
        (R c - alt (fun w => T (slot w c)))

theorem integrate (k a b : ℕ) (hg : CoarseGlobal k) (hf : Filling.Statement k) :
    ∃ G F : ℕ, 1 ≤ G ∧ 1 ≤ F ∧ Integrated k a b G F := by
  obtain ⟨G,hG,global⟩ := hg
  obtain ⟨F,hF,fill⟩ := hf
  refine ⟨G,F,hG,hF,?_⟩
  intro n hn
  obtain ⟨P,hP⟩ := global n hn
  obtain ⟨Q,hQ⟩ := fill (n^G+1)
  refine ⟨max P Q,?_⟩
  intro p hp hlarge V _ _ B hB D R hR hs hπ
  have hf : Fills B (n^G+1) ((n^G+1+2)^F*D) R := by
    intro u hu c q hq
    apply hQ (p := p) ((le_max_right _ _).trans hlarge) B hB R hs hπ hu c q
    simpa [horizontal,point,Pi.single_apply,funext_iff,alt,Finset.sum_apply] using hq
  let S := (Cube.values R).image (vertical (H := Domain p a b))
  have hS : S.card ≤ 2^n := card_image_le.trans hR
  obtain ⟨T,d,U,hd,ht,hU,hT,he⟩ := hP (p := p) (e := a) (t := 1)
    ((le_max_left _ _).trans hlarge) (domain_exponent (b := b))
    (lifted B hB D R) (stable B hB D R) S hS basis
    (fun c => ⟨_,mem_image_of_mem _ (Cube.value_mem R c),move B hB D R c⟩)
  exact project_output (T := T) (U := U) hB hf hd ht hU hT he

omit [Module ℚ V] in
theorem Bounds.transport {B : Balls V} {d : ℕ} {U : Fin d → V} {x y u : V}
    (h : Bounds A F t L) (hclose : B.near (A*D) (x-y))
    (hx : Thick B ((t+1)*(A*D)+(t+1+2)^F*(A*D)) (IBox t U) (x-u)) :
    Thick B (L*D) (IBox L U) (y-u) := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨z,hz.mono h.base,?_⟩
  have hrad := Nat.mul_le_mul_right D h.error
  rw [charge,add_mul,add_mul,mul_assoc,mul_assoc ((t+1+2)^F)] at hrad
  apply B.mono hrad
  rw [show y-u-z = (x-u-z)-(x-y) by abel]
  exact B.minus he hclose

#print axioms integrate
#print axioms Bounds.transport
end Cyclic.Orders.Agreement.Moves
end
