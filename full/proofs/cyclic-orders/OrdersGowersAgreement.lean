import OrdersGowersAgreementAnchor
import OrdersGowersAgreementFamily
import OrdersGowersAgreementBits

/-! Sparse initialization of the arbitrary-order vertex hierarchy. The
pre-anchored version also permits later choices of precision without
changing either the anchor or the derivative models. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Start
variable {H : Type} [AddCommGroup H] [Fintype H] {d n c : ℕ}
  {A : H → Prop} {q : H → ℝ}

theorem assemble (M : H → Finset (H → ℝ))
    (hs : ∀ u, (M u).card ≤ 2^(c*((n+1)*2^d)))
    (hf : ∀ u, ∀ f ∈ M u, NP (d-1) (((n+1)*2^d)^c) f)
    (hm : eps (n+1) ≤ pr (marked (exactCube (d:=d+1) A q) (edge q M))) :
    ∃ V : H → Prop, (∀ x, V x → A x) ∧
      eps (massBits (d+1) n) ≤ pr (exactCube (d:=d+1) V q) ∧
      ∀ L B : ℕ,
        countBits (d+1) (c*((n+1)*2^d)) (sampleBits (d+1) n L) ≤ B →
        ((n+1)*2^d)^c + ((n+1)*2^d)^c ≤ B →
        ∃ g : H → ℝ, (∀ x, V x → g x = q x) ∧
          VertexExpansion (d+1) (d-1) B (eps L) g := by
  have h₂ := pow_le_pow_left₀ (eps_pos _).le hm 2
  rw [← base_eq] at h₂
  obtain ⟨V,hV,hv,hbad⟩ := anchor (eps_pos (badBits (d+1) n)) (eps_pos _) h₂
  rw [← eps_pow] at hv
  rw [← eps_add] at hbad
  refine ⟨V,hV,hv,?_⟩
  intro L B hcard hbits
  have hle : eps (linkBits (d+1) n) ≤ eps (massBits (d+1) n) :=
    eps_le (by unfold linkBits badBits; omega)
  obtain ⟨U,T,Y,s,t,hU,hT,hY,hs',h0,ht,hjoin⟩ :=
    connect (edge q M) q V (eps_pos (errBits (d+1) L)) (eps_pos _) hle hbad
      (link_le (d+1) n) hv
  let g (x : H) := q (x+s x)
  refine ⟨g,fun x hx => by simp only [g,h0 x hx,add_zero],family M U T Y,?_,?_,?_⟩
  · have hcost := cost_le (d+1) n L
    exact (family_size hs (hU.trans hcost) (hT.trans hcost)
      (fun w => (hY w).trans hcost)).trans (Nat.pow_le_pow_right (by decide) hcard)
  · exact fun f h => (family_np hf f h).mono hbits
  · apply le_trans _ (hjoin.trans (error_le _ _))
    exact pr_mono fun _ hx hz => hx (expand hs' ht hz)

end Start
open Start

theorem anchored {k a b : ℕ} (hk : 2 ≤ k) (ih : SparseReal (k-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
      eps n ≤ pr (exactCube (d:=k) A q) →
      ∃ V : Domain p a b → Prop, (∀ x, V x → A x) ∧
        eps (C*n) ≤ pr (exactCube (d:=k) V q) ∧
        ∀ L : ℕ, n ≤ L → ∃ g : Domain p a b → ℝ, (∀ x, V x → g x = q x) ∧
          VertexExpansion k (k-2) (L^C) (eps L) g := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Nat.succ_sub_one] at ih
  obtain ⟨c,_,hc⟩ := lists ih
  obtain ⟨C,hC,H⟩ := rates d c
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := hc n hn
  refine ⟨P,?_⟩
  intro p _ hp A q hq
  choose M hs hf hM using fun u => hP hp (fun x => q (x+u)-q x)
  obtain ⟨V,hV,hv,h⟩ := assemble M hs hf (mark M hM hq)
  refine ⟨V,hV,(eps_le (H n n hn le_rfl).1).trans hv,fun L hL => ?_⟩
  exact h L (L^C) (H n L hn hL).2.1 (H n L hn hL).2.2

theorem initial {k a b : ℕ} (hk : 2 ≤ k) (ih : SparseReal (k-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n L : ℕ, 2 ≤ n → n ≤ L → ∃ P : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
      ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
      eps n ≤ pr (exactCube (d:=k) A q) →
      ∃ (V : Domain p a b → Prop) (g : Domain p a b → ℝ), (∀ x, V x → A x) ∧
        eps (C*n) ≤ pr (exactCube (d:=k) V q) ∧ (∀ x, V x → g x = q x) ∧
          VertexExpansion k (k-2) (L^C) (eps L) g := by
  obtain ⟨C,hC,H⟩ := anchored hk ih
  refine ⟨C,hC,fun n L hn hL => ?_⟩
  obtain ⟨P,hP⟩ := H n hn
  refine ⟨P,?_⟩
  intro p _ hp A q hq
  obtain ⟨V,hV,hv,h⟩ := hP hp A q hq
  obtain ⟨g,hg,hg'⟩ := h L hL
  exact ⟨V,g,hV,hv,hg,hg'⟩

#print axioms Start.assemble
#print axioms anchored
#print axioms initial
end Cyclic.Orders.Agreement
end
