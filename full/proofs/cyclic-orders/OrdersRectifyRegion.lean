import OrdersRectifyCocycle

/-! It suffices to compare inner shifts on a finite set of
base points contained in the outer region. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]

structure Region (S T : X → Prop) (v : I → X) : Prop where
  subset : ∀ x, T x → S x
  base : ∀ i, S (v i)
  pair : ∀ i j, S (v i+v j)
  moved : ∀ x, T x → ∀ i, S (x+v i)
  triple : ∀ x, T x → ∀ i j, S (x+v i+v j)
  shift : ∀ x, T x → Shift v x

theorem rectify {S T : X → Prop} {v : I → X} (hv : Region S T v)
    (h : Long π L) (hL : (M:ℝ)^4*(4*R) ≤ L) (f : X → G)
    (ha : ∀ x y, Valid S x y → Admissible π M R (defect f x y)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M^100 ∧ ∃ b : X → G,
      (∀ x, T x → TorsionAt (M^2) (b x)) ∧
      ∀ x y, Valid T x y →
        Close π (m*R) (defect (fun x => m • f x-b x) x y) := by
  obtain ⟨P⟩ := get_parts ha
  have hm (x) (hx : T x) (i) : Valid S x (v i) :=
    ⟨hv.subset x hx,hv.base i,hv.moved x hx i⟩
  obtain ⟨m,h₁,h₂,b,hb,he⟩ := bezout (Q:=M) v P.tau T hv.shift
    (fun i j => P.bounded _ _ ⟨hv.base i,hv.base j,hv.pair i j⟩)
    (fun x hx i => P.bounded _ _ (hm x hx i))
    (fun x hx i j => P.flip h hL _ _ _ (hm x hx i)
      ⟨hv.moved _ hx _,hv.base _,hv.triple _ hx _ _⟩ (hm x hx j)
      ⟨hv.moved _ hx _,hv.base _,hv.triple _ hx _ _⟩)
    (fun x y hx hy hxy i => P.telescope h hL _ _ _
      ⟨hv.subset _ hx,hv.subset _ hy,hv.subset _ hxy⟩ (hm _ hxy i)
      ⟨hv.subset _ hx,hv.moved _ hy i,by rw [← add_assoc];exact hv.moved _ hxy i⟩ (hm y hy i))
  refine ⟨m,h₁,h₂,b,hb,?_⟩
  rintro x y ⟨hx,hy,hxy⟩
  have H : Close π R (π (P.z x y)) :=
    ⟨_,P.small _ _ ⟨hv.subset x hx,hv.subset y hy,hv.subset _ hxy⟩,rfl⟩
  have hh := he _ _ hx hy hxy
  unfold Parts.tau at hh
  rw [smul_sub] at hh
  have e : defect (fun x => m • f x-b x) x y = m • π (P.z x y) := by
    rw [← sub_sub_cancel (m • defect f x y) (m • π (P.z x y)),hh]
    unfold defect
    rw [smul_sub,smul_add]
    dsimp only
    rw [sub_add_sub_comm,sub_sub_sub_comm]
  rw [e]
  exact H.nsmul m

#print axioms rectify
end Cyclic.Orders.Joint.Rectify
end
