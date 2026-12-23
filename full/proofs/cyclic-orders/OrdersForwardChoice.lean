import OrdersBracketForwardDefs
import OrdersGowersVariableDefs
import OrdersDescentNP

/-! A single pullback records all the temporary covers. Diagonal
errors are added as choices from product alphabets, without discarding
any points. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j a b c d L M : ℕ} {H K : Type} [AddCommGroup H] [AddCommGroup K]

def Forward (k j a b : ℕ) : Prop :=
  ∃ c : ℕ, ∃ h : a ≤ c, ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
    ∀ g : Domain p a b → ℝ, VertexExpansion k j L η g →
    ∃ Z : Domain p c b → ℝ, NP (k-1) (L^C) Z ∧
      ∃ T : Domain p c b → Domain p c b → ℝ, Choice j (L^C) T ∧
        Cube.pr (fun x => g (project p b h x) ≠ Z x + T x x) ≤ C*η

theorem project_trans {p : ℕ} [NeZero p] (hab : a ≤ c) (hcd : c ≤ d)
    (x : Domain p d b) :
    project p b hab (project p b hcd x) = project p b (hab.trans hcd) x := by
  let n := fun i => (x i).val
  have he : x = fun i => ((n i : ℤ) : ZMod (p^d)) := by
    funext i
    simp [n]
  rw [he,project_cast,project_cast,project_cast]

theorem Choice.add_pull {T : H → H → ℝ} {U : K → K → ℝ} (h : Choice (j+1) L T)
    (g : Choice j M U) (π : K →+ H) :
    Choice (j+1) (L+M) (fun x y => T (π x) (π y) + U x y) := by
  obtain ⟨S,hS,hf,ht⟩ := h
  obtain ⟨R,hR,hg,hu⟩ := g
  refine ⟨(S ×ˢ R).image (fun z => fun y => z.1 (π y) + z.2 y),?_,?_,?_⟩
  · apply card_image_le.trans
    rw [card_product,pow_add]
    exact Nat.mul_le_mul hS hR
  · intro f h
    obtain ⟨⟨s,r⟩,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hr⟩ := mem_product.mp hz
    exact ((hf s hs).comp π).add ((hg r hr).degree (Nat.le_succ _))
  · exact fun x => mem_image.mpr ⟨(T (π x),U x),mem_product.mpr ⟨ht _,hu _⟩,rfl⟩

theorem terminal_forward (h : Terminal k a b) : Forward k 0 a b := by
  obtain ⟨C,hC,U⟩ := h
  refine ⟨a,le_rfl,C,hC,?_⟩
  intro L hL
  obtain ⟨P,hP⟩ := U L hL
  refine ⟨P,?_⟩
  intro p _ hp η he hη g hg
  obtain ⟨f,hf,m,hm,hg'⟩ := hP hp he hη g hg
  refine ⟨f,hf,(fun x _ => m x),?_,?_⟩
  · refine ⟨(Cube.values m).image (fun r => fun _ : Domain p a b => r),card_image_le.trans hm,?_,?_⟩
    · intro u hu
      obtain ⟨r,_,rfl⟩ := mem_image.mp hu
      exact NP.const _ _ _ _
    · exact fun x => mem_image.mpr ⟨m x,mem_image_of_mem m (mem_univ _),rfl⟩
  · have pr0 (x : Domain p a b) : project p b (le_refl a) x = x := by
      let n := fun i => ((x i).val : ℤ)
      have hh := project_cast (p := p) (le_refl a) n
      simpa [n] using hh
    simpa only [pr0] using hg'

#print axioms terminal_forward
#print axioms Choice.add_pull
end Cyclic.Orders.Agreement
end
