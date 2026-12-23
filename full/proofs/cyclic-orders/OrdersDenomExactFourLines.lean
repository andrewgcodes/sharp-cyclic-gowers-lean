import OrdersDenomExactFourThin
import OrdersOrderedNearFour

/-! Freeze the visible colors directly on pairs. Then refine the rows
and the columns in turn, keeping the rank conclusions only on the final
retained sections. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

variable {n m p r s d : ℕ}

lemma LineRank.restrict {A B : ZMod p → Prop} {f : ZMod p → Vec d}
    (h : LineRank n A f) (hsub : ∀ x, B x → A x) (hm : n ≤ m) : LineRank m B f := by
  obtain ⟨r,hr,U,c,h⟩ := h
  exact ⟨r,hr.trans hm,U,c,fun x hx => h x (hsub x hx)⟩

namespace Thin

lemma visible [NeZero p] {D : ZMod p × ZMod p → Prop} {Z : ZMod p → Vec r}
    {Y : ZMod p → Vec s} (hn : 2 ≤ n) (hD : eps n ≤ pr D) (hZ : Lifts n Z) (hY : Lifts n Y) :
    ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (9*n) ≤ pr S ∧
      Freiman (fun a => ∃ x, S (a,x)) Z ∧ Freiman (fun x => ∃ a, S (a,x)) Y := by
  obtain ⟨a,ha⟩ := freiman_color hZ
  obtain ⟨x,hx⟩ := freiman_color hY
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j := 2*n+4) (fun u : ZMod p × ZMod p => a u.1) hD
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j := 2*n+4) (fun u : ZMod p × ZMod p => x u.2) hi
  let S := fun u : ZMod p × ZMod p => x u.2 = j ∧ a u.1 = i ∧ D u
  have hl (v) (hv : ∃ w, S (v,w)) : a v = i := hv.choose_spec.2.1
  have hr (w) (hw : ∃ v, S (v,w)) : x w = j := hw.choose_spec.1
  exact ⟨S,fun _ h => h.2.2,(eps_le (by omega : n+(2*n+4)+(2*n+4) ≤ 9*n)).trans hj,
    fun _ _ _ _ h₁ h₂ h₃ h₄ => ha i _ _ _ _ (hl _ h₁) (hl _ h₂) (hl _ h₃) (hl _ h₄),
    fun _ _ _ _ h₁ h₂ h₃ h₄ => hx j _ _ _ _ (hr _ h₁) (hr _ h₂) (hr _ h₃) (hr _ h₄)⟩

theorem one_axis : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ} (D : ZMod p × ZMod p → Prop)
      (f : ZMod p → ZMod p → Vec d),
      eps n ≤ pr D → (∀ a, Freiman (fun x => D (a,x)) (f a)) →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*n) ≤ pr S ∧
        ∀ a, LineRank (C*n) (fun x => S (a,x)) (f a) := by
  obtain ⟨A,hA,lift⟩ := graph_lifts 2 (by decide)
  refine ⟨2+A,by omega,?_⟩
  intro n hn p _ d D f hD hf
  let U := fun a => eps (2*n) ≤ pr (fun x => D (a,x))
  have hs (a) : ∃ S : ZMod p → Prop, (∀ x, S x → D (a,x)) ∧
      (U a → eps (A*n) ≤ pr S) ∧ LineRank ((2+A)*n) S (f a) := by
    by_cases h : U a
    · obtain ⟨S,hS,hd,r,Z,V,c,hZ,he⟩ := lift n hn (fun x => D (a,x)) (f a) h (hf a)
      exact ⟨S,hS,fun _ => hd,r,hZ.size.trans (Nat.mul_le_mul_right _ (by omega)),
        V,c,fun x hx => ⟨Z x,he x hx⟩⟩
    exact ⟨fun _ => False,fun _ e => e.elim,fun hu => (h hu).elim,
      0,Nat.zero_le _,0,0,fun _ e => e.elim⟩
  choose S hsub hm hr using hs
  refine ⟨fun u => S u.1 u.2,fun u => hsub u.1 u.2,?_,hr⟩
  rw [Nat.add_mul,Ordered.eps_add']
  exact (mul_le_mul_of_nonneg_right (Ordered.prune_both (by omega) hD) (eps_pos _).le).trans
    (Cube.pr_partial U S hm)

theorem both_axes : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ} (D : ZMod p × ZMod p → Prop)
      (f : ZMod p → ZMod p → Vec d),
      eps n ≤ pr D → Separate D f →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*n) ≤ pr S ∧
        (∀ a, LineRank (C*n) (fun x => S (a,x)) (f a)) ∧
        ∀ x, LineRank (C*n) (fun a => S (a,x)) (fun a => f a x) := by
  obtain ⟨C,hC,h⟩ := one_axis
  refine ⟨C*C,Nat.mul_pos hC hC,?_⟩
  intro n hn p _ d D f hD hf
  obtain ⟨S,hs,hd,hr⟩ := h n hn D f hD hf.1
  have hswap (S : ZMod p × ZMod p → Prop) :
      pr (fun z : ZMod p × ZMod p => S (z.2,z.1)) = pr S :=
    Ordered.pr_bij (Equiv.prodComm _ _) S
  have hcol (x) : Freiman (fun a => S (a,x)) (fun a => f a x) :=
    fun _ _ _ _ h₁ h₂ h₃ h₄ => hf.2 x _ _ _ _ (hs _ h₁) (hs _ h₂) (hs _ h₃) (hs _ h₄)
  obtain ⟨T,hT,hp,hc⟩ := h (C*n) (hn.trans (Nat.le_mul_of_pos_left _ hC))
    (fun z => S (z.2,z.1)) (fun x a => f a x) (hd.trans_eq (hswap _).symm) hcol
  rw [Nat.mul_assoc]
  exact ⟨fun u => T (u.2,u.1),fun u hu => hs _ (hT (u.2,u.1) hu),hp.trans_eq (hswap _).symm,
    fun a => (hr a).restrict (fun x => hT (x,a)) (Nat.le_mul_of_pos_left _ hC),hc⟩

#print axioms visible
#print axioms both_axes
end Thin
end Cyclic.Orders.NearFour.Exact
end
