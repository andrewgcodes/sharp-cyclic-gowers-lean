import OrdersScaledPassAll

/-! Choose a common pair of palette labels. At each
represented total take a reference from this same set of
triples, and separately fix a base for the unary comparisons. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open Drop (Trio)
open NearFour.Exact
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D q L N B : ℕ}
variable {w : Formal (ZMod p)} {R : Charts π cover E j k}
open Drop (move)
open NearFour.Three (Enforce labels together)
variable {S : ZMod p → Prop} {M c' : ℕ} {t t' : Trio (ZMod p)}
    {o : ZMod p × ZMod p} {u v z : Formal (ZMod p)}
variable {P : Selection π F S q s c' L a c N B}

section
def picked (E : Table π n m F) (T : ZMod p → Prop) (i : Idx n × Idx n)
    (x : Trio (ZMod p)) := on_rows T x ∧ label E x = i

theorem pick (E : Table π n m F) {T : ZMod p → Prop} (hT : eps s ≤ pr T) :
    ∃ i, eps (s+(s+s)+(n+n)) ≤ pr (picked E T i) := by
  have hR : eps (s+(s+s)) ≤ pr (on_rows T) := by
    rw [Drop.eadd,Drop.eadd,show pr (on_rows T) = pr T * pr (fun y : ZMod p × ZMod p =>
      T y.1 ∧ T y.2) from Drop.indep T (fun y : ZMod p × ZMod p => T y.1 ∧ T y.2),
      Drop.indep T T]
    exact mul_le_mul hT (mul_self_le_mul_self (Drop.epos _).le hT)
      (mul_nonneg (Drop.epos _).le (Drop.epos _).le) (Cube.pr_range _).1
  exact Drop.freeze (on_rows T) (label E) (by simp [Idx,pow_add]) hR

lemma references (E : Table π n m F) (T : ZMod p → Prop) (i : Idx n × Idx n) :
    ∃ f : ZMod p → Trio (ZMod p), ∀ x, picked E T i x →
      picked E T i (f (Drop.total x)) ∧ Drop.total x = Drop.total (f (Drop.total x)) := by
  have sel (y : ZMod p) : ∃ t : Trio (ZMod p), ∀ x, picked E T i x → Drop.total x = y →
      picked E T i t ∧ y = Drop.total t := by
    by_cases h : ∃ t, picked E T i t ∧ y = Drop.total t
    · exact ⟨h.choose,fun _ _ _ => h.choose_spec⟩
    exact ⟨0,fun x hx he => (h ⟨x,hx,he.symm⟩).elim⟩
  choose f hf using sel
  exact ⟨f,fun x hx => hf _ x hx rfl⟩

#print axioms pick
#print axioms references

theorem lock (E : Table π n m F) {Q : Trio (ZMod p) → Prop} (hQ : eps s ≤ pr Q)
    (g : Fin b → ZMod p × ZMod p) :
    ∃ x₀ : Trio (ZMod p), Q x₀ ∧ eps (s+(n+(n+n))*b) ≤
      pr (fun x => Q x ∧ ∀ i, unary E (g i) x = unary E (g i) x₀) := by
  let f (x : Trio (ZMod p)) := fun i => unary E (g i) x
  have hi : Fintype.card (Fin b → Idx n × Idx n × Idx n) ≤ 2^((n+(n+n))*b) := by
    simp [Idx,pow_add,pow_mul]
  obtain ⟨y,hy⟩ := Drop.freeze Q f hi hQ
  obtain ⟨x₀,he,hx⟩ := Cube.pr_exists ((Drop.epos _).trans_le hy)
  exact ⟨x₀,he,hy.trans (Cube.pr_mono fun x h => ⟨h.1,fun i => congrFun (h.2.trans hx.symm) i⟩)⟩

#print axioms lock
end

end Cyclic.Orders.Joint.ScaledPair
end
