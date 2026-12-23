import OrdersMomentsTame

/-! Use the previously proved exact order only on the selected rows.
Their pointwise lower representations hold everywhere. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Propagate
open Moments (Row Removal)
variable {k e d L M : ℕ} {H : Type} [AddCommGroup H]

def Local (e n M : ℕ) (K : Finset (H → ℝ)) (f : H → ℝ) : Prop :=
  ∀ (S : Finset H) (x : H), Span S n x → N e M K S (f x)

lemma localize (e n : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L : ℕ}, 2 ≤ L →
      ∀ {D : Finset (H → ℝ)}, Dict e L D →
      ∃ K, Dict e (L^C) K ∧ ∀ f : H → ℝ, (∀ x, N e L D {x} (f x)) → Local e n (L^C) K f := by
  obtain ⟨u,hu,comp⟩ := compression e
  obtain ⟨C,hC,hb⟩ := (Rate.self.add (.const n)).pow u
  refine ⟨C,hC,?_⟩
  intro H _ L hL D hD
  have ha : L ≤ L+n := Nat.le_add_right _ _
  obtain ⟨K,_,hK,hc⟩ := comp _ (hL.trans ha) (hD.mono ha)
  refine ⟨K,hK.mono (hb L hL),?_⟩
  intro f hf S x hx
  apply N.mono _ (hb L hL)
  refine hc ?_ ((hf x).mono ha)
  intro t ht
  rw [mem_singleton.mp ht]
  exact hx.mono ((Nat.le_add_left _ _).trans (le_two _))

lemma controls_enlarge {D K U : Finset (H → ℝ)} (hc : Controls e L M U D)
    {n : ℕ} (hm : M ≤ n) (hs : D ⊆ K) : Controls e L n U K :=
  fun f hf c S hw => (hc f hf c S hw).weaken le_rfl hm hs (Subset.refl _)

lemma union_dict {r : ℕ} {J : Fin r → Finset (H → ℝ)}
    (h : ∀ i, Dict e L (J i)) (hr : r ≤ M) :
    Dict e ((M+1)*L) (univ.biUnion J) := by
  constructor
  · refine card_biUnion_le.trans ((sum_le_sum fun i _ => (h i).1).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro f hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    exact ((h i).2 _ hi).mono (Nat.le_mul_of_pos_left _ (by omega))

set_option maxHeartbeats 500000 in
theorem weak_lower (e k a b : ℕ) (he : 1 ≤ e) (hprev : Exact (e-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
      ∀ {d : ℕ} {F : Fin d → Domain p a b → ℝ}, d ≤ L → (∀ j, NP e L (F j)) →
      ∀ {r : ℕ} {w : Fin r → Row d}, r ≤ d →
      ∀ {J : Type} [Fintype J], Fintype.card J ≤ L+(L+L) → (∀ i, Frequent e k L J F (w i)) →
      ∃ K, Dict (e-1) (L^C) K ∧ ∀ i, Local (e-1) e (L^C) K (pairFn (w i) F) := by
  obtain ⟨c,hc,tame'⟩ := tame e k a b he
  obtain ⟨u,hu,hx⟩ := hprev
  obtain ⟨v,hv,hl⟩ := localize (e-1) e
  obtain ⟨C,hC,hb⟩ := ((Rate.self.add (.const 1)).mul ((Rate.self.pow c).pow u)).pow v
  refine ⟨C,hC,?_⟩
  intro L hL
  have hL' := hL.trans (le_pow hc)
  obtain ⟨P,hP⟩ := tame' L hL
  obtain ⟨R,hR⟩ := hx (L^c) hL'
  refine ⟨max P R,?_⟩
  intro p _ hp d F hd hf r w hr J _ hJ hw
  let dec : DecidableEq (Domain p a b → ℝ) := fun x y => Classical.propDecidable (x=y)
  obtain ⟨D,hD,hg⟩ := hP ((le_max_left _ _).trans hp) hd hf
  have hgood (i : Fin r) : ∀ q : Params (e-1+1) (Domain p a b),
      Good (e-1) (L^c) D (pairFn (w i) F) q := by
    rw [Nat.sub_add_cancel he]
    exact hg hJ (hw i)
  choose T hT ht using fun i =>
    hR ((le_max_right _ _).trans hp) hD _ (hgood i)
  have h₁ := union_dict hT (hr.trans hd)
  have hm : (L^c)^u ≤ (L+1)*(L^c)^u := Nat.le_mul_of_pos_left _ (by omega)
  have hbad := (hL'.trans (le_pow hu)).trans hm
  obtain ⟨K,hK,hk⟩ := hl hbad h₁
  refine ⟨K,hK.mono (hb L hL),?_⟩
  intro i
  have hl' := hk (pairFn (w i) F) (fun x => (ht i x).weaken le_rfl hm
    (subset_biUnion_of_mem T (mem_univ i)) (Subset.refl _))
  exact fun S x h => (hl' S x h).mono (hb L hL)

end Reduce
#print axioms Reduce.weak_lower
end Cyclic.Orders.Agreement
end
