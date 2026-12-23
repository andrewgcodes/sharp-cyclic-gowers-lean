import OrdersGowersVariableDefs
import OrdersCoordTrunc

/-! Enumerate rows on the full cube before sampling. At weight zero
all entries are constant, so evaluating them at zero is exact. -/
noncomputable section
namespace Cyclic.Orders.Agreement.VariableStep
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j L : ℕ} {H : Type} [AddCommGroup H] {S : Finset (H → ℝ)}

lemma value_exists {X Y : Type} [Fintype X] {f : X → Y} {y : Y} (h : y ∈ Cube.values f) :
    ∃ x, f x = y := by
  obtain ⟨x,_,e⟩ := mem_image.mp h
  exact ⟨x,e⟩

omit [AddCommGroup H] in
lemma row_card (k : ℕ) (hs : S.card ≤ 2^L) :
    Fintype.card (Word k → ↥S) ≤ 2^(L*2^k) := by
  rw [Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,Fintype.card_coe,pow_mul]
  exact Nat.pow_le_pow_left hs _

variable [Fintype H] {η : ℝ} {g : H → ℝ}

theorem realize (h : VertexExpansion k j L η g) (he : η < 1) :
    ∃ (S : Finset (H → ℝ)) (F : Params k H → Word k → H → ℝ),
      S.card ≤ 2^L ∧ (∀ f ∈ S, NP j L f) ∧ (∀ c w, F c w ∈ S) ∧
      pr (fun c => ¬ alt (fun w => g (slot w c)) = ∑ w, F c w (slot w c)) ≤ η := by
  obtain ⟨S,hs,hS,hx⟩ := h
  let P (c : Params k H) (A : Word k → H → ℝ) :=
    (∀ w, A w ∈ S) ∧ alt (fun w => g (slot w c)) = ∑ w, A w (slot w c)
  have hp : 0 < pr (fun c => ∃ A, P c A) := by
    change pr (fun c => ¬ ∃ A, P c A) ≤ η at hx
    rw [Cube.pr_not] at hx
    linarith
  obtain ⟨_,B,hB,_⟩ := Cube.pr_exists hp
  have hf (c) : ∃ A, (∀ w, A w ∈ S) ∧ ((∃ A', P c A') → P c A) := by
    by_cases hc : ∃ A, P c A
    · obtain ⟨A,hA⟩ := hc
      exact ⟨A,hA.1,fun _ => hA⟩
    exact ⟨B,hB,fun h => (hc h).elim⟩
  choose F hF heq using hf
  refine ⟨S,F,hs,hS,hF,(Cube.pr_mono ?_).trans hx⟩
  exact fun c h h' => h (heq c h').2

omit [AddCommGroup H] in
theorem moment_card (hs : S.card ≤ 2^L) {F : Params k H → Word k → H → ℝ}
    (hf : ∀ c w, F c w ∈ S) :
    (Cube.values (Function.uncurry (moment F))).card ≤ 2^(k+L*2^k) := by
  let f (z : Word k × (Word k → ↥S)) : H → ℝ :=
    ∑ w : Word k, if z.1 ⊆ w then (z.2 w).1 else 0
  have hsub : Cube.values (Function.uncurry (moment F)) ⊆ univ.image f := by
    intro y hy
    obtain ⟨⟨u,c⟩,rfl⟩ := value_exists hy
    exact mem_image.mpr ⟨(u,fun w => ⟨F c w,hf c w⟩),mem_univ _,rfl⟩
  apply ((card_le_card hsub).trans card_image_le).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,pow_add]
  exact Nat.mul_le_mul_left _ (row_card k hs)

theorem alphabet (h : VertexExpansion k 0 L η g) :
    ∃ U : Finset ℝ, U.card ≤ 2^(L*2^k) ∧
      pr (fun c : Params k H => alt (fun w => g (slot w c)) ∉ U) ≤ η := by
  obtain ⟨S,hs,hS,hx⟩ := h
  let f (z : Word k → ↥S) := ∑ w, (z w).1 0
  refine ⟨univ.image f,card_image_le.trans (by rw [card_univ]; exact row_card k hs),
    (Cube.pr_mono ?_).trans hx⟩
  rintro c h ⟨A,hA,he⟩
  apply h
  refine mem_image.mpr ⟨fun w => ⟨A w,hA w⟩,mem_univ _,?_⟩
  rw [he]
  exact sum_congr rfl fun w _ => ((hS _ (hA w)).zero_const _).symm

#print axioms realize
#print axioms moment_card
#print axioms alphabet
end Cyclic.Orders.Agreement.VariableStep
end
