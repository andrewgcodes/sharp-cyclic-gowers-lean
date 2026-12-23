import OrdersWalkBoundWords

/-! Use one translate and two additive defects to
restore a total row. All tags are joint over the output values. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Ordered (Idx)
open Denom.Exact (IBox ev enum total_box)
open NearFour.Exact.Spectral (boxBalls)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    {B : Balls V} {f : H → V}

theorem restore (h : Palette n B f) {S : H → Prop} (hs : eps s ≤ pr S) :
    ∃ (P : Idx (s+1+n+n) → V) (i : H → Idx (s+1+n+n)),
      ∀ x, ∃ a b, S a ∧ S b ∧ B.near (n+n) (f x - P (i x) - (f a-f b)) := by
  obtain ⟨Q,hQ⟩ := h
  choose k hk using hQ
  obtain ⟨v,_,_,hv⟩ := Ordered.tag_cover hs
  let M := Idx (s+1) × Idx n × Idx n
  have hM : Fintype.card M = 2^(s+1+n+n) := by
    simp only [M,Idx,Fintype.card_prod,Fintype.card_fin,pow_add,mul_assoc]
  let σ : M ≃ Idx (s+1+n+n) := Fintype.equivFinOfCardEq hM
  let T (z : M) := f (v z.1) + Q z.2.1 - Q z.2.2
  have ht (x : H) : ∃ i, ∃ a b, S a ∧ S b ∧
      B.near (n+n) (f x - (T ∘ σ.symm) i - (f a-f b)) := by
    obtain ⟨i,a,b,ha,hb,he,_⟩ := hv x
    refine ⟨σ (i,k x b,k (v i) a),a,b,ha,hb,?_⟩
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    have hx := hk x b
    rw [he] at hx
    dsimp only [T]
    convert B.minus hx (hk (v i) a) using 1
    abel
  choose i hi using ht
  exact ⟨_,i,hi⟩

#print axioms restore
end Cyclic.Orders.Joint.Walks
end
