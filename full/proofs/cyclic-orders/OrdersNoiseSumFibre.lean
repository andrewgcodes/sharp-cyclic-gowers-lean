import OrdersNoiseRadiusError

/-! To decode the independent input and noise, it suffices
to record the noisy output and one of the possible input
differences at that output. Only the support matters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
variable {α β ω : Type} [Fintype α] [Fintype β] [Fintype ω]


lemma decode (μ : Law ω) (f : ω → α) (g : ω → β)
    (h : ∀ a b, 0 < μ.mass a → 0 < μ.mass b → f a = f b → g a = g b → a = b) :
    μ.H ≤ (μ.map f).H + Real.log (Fintype.card β) := by
  let _ := μ.type_nonempty
  let S : Set ω := {a | 0 < μ.mass a}
  let j : ω → α × β := fun a => (f a,g a)
  have hi : Set.InjOn j S := fun a ha b hb he =>
    h a b ha hb (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hm : (μ.map j).map (Function.invFunOn j S) = μ := by
    rw [Law.map_map]
    exact (μ.map_congr (Y:=fun a => a) fun a ha => hi.leftInvOn_invFunOn ha).trans μ.map_id
  have h₀ := ent_map_le (μ.map j) (Function.invFunOn j S)
  rw [hm] at h₀
  exact h₀.trans ((μ.subadd f g).trans (add_le_add le_rfl (μ.map g).H_card))

variable [Nonempty α]

theorem ambiguity (N : Law G) (f : α → G) (δ : α → α → β)
    (h : ∀ a b c g u v, 0 < N.mass g → 0 < N.mass u → 0 < N.mass v →
      g + f a = v + f c → u + f b = v + f c → δ a c = δ b c → a = b) :
    Real.log (Fintype.card α) ≤ N.cost ((Law.unif α).map f) + Real.log (Fintype.card β) := by
  let μ := N.prod (Law.unif α)
  let y (z : G × α) := z.1 + f z.2
  let good (x : G) (z : G × α) := 0 < N.mass z.1 ∧ y z = x
  have ref (x : G) : ∃ z, (∃ w, good x w) → good x z := by
    by_cases hw : ∃ w, good x w
    · exact ⟨hw.choose,fun _ => hw.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun he => (hw he).elim⟩
  choose r hr using ref
  let tag (z : G × α) := δ z.2 (r (y z)).2
  have hs (z : G × α) (hz : 0 < μ.mass z) : 0 < N.mass z.1 := by
    apply lt_of_le_of_ne (N.nn _)
    intro he
    change 0 < (N.prod (Law.unif α)).mass (z.1,z.2) at hz
    rw [Law.prod_mass,← he,zero_mul] at hz
    exact lt_irrefl _ hz
  have hn : μ.H ≤ (μ.map y).H + Real.log (Fintype.card β) := by
    apply decode μ y tag
    intro a b ha hb he ht
    obtain ⟨hv,hy⟩ := hr (y b) ⟨b,hs b hb,rfl⟩
    unfold tag at ht
    rw [he] at ht
    have hab := h _ _ _ _ _ _ (hs a ha) (hs b hb) hv (he.trans hy.symm) hy.symm ht
    change a.1 + f a.2 = b.1 + f b.2 at he
    rw [hab] at he
    exact Prod.ext (add_right_cancel he) hab
  have hy : μ.map y = N.conv ((Law.unif α).map f) := by
    apply Law.avg_ext
    intro w
    simp only [μ,Law.avg_map,Law.avg_prod,Law.avg_conv,y]
  rw [hy,show μ = N.prod (Law.unif α) from rfl,Law.prod_H,Law.unif_H] at hn
  unfold Law.cost
  linarith only [hn]

#print axioms decode
#print axioms ambiguity

end Cyclic.Orders.Joint.Smoothed
end
