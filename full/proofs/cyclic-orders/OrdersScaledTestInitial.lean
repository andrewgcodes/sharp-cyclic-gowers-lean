import OrdersScaledTestRestricted

/-! Freeze the translated partners and defect indices
for the first test. A previous restriction may already have
fixed the private row multipliers. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx pr_bij)
open NearFour (Vec Formal)
open NearFour.Metric (Close)
open Cube (pr pr_mono pr_partial)
open Sharp (eps)
open Drop (Trio move total assemble)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I X : Type} [AddCommGroup G] [Fintype I] [AddCommGroup I] [Fintype X] [Nonempty X]
    {m n j k d e r l b A C t s a : ℕ}
    {π : Vec r →+ G} {W : Fin e → G}


open Tests (density other)

structure Initial (π : Vec r →+ G) (j l m n s : ℕ) (W : Fin e → G)
    (P : I → Fin d → G) (key : I → I → Idx k) (S : I → Prop) where
  a : Fin j → I
  c : Fin j → Idx k
  T : I → Prop
  u : ℕ
  U : Fin u → G
  D : ℕ
  lo : 1 ≤ D
  hi : D ≤ 2^n
  pop : eps (density j k s) ≤ pr T
  valid : ∀ x, T x → S x
  live : ∀ x, T x → ∀ i, S (other a x i)
  same : ∀ x, T x → Tests.code key a x = c
  test : ∀ x, T x → Pass π l m P W U D (other a x)

theorem first (key : I → I → Idx k) (S : I → Prop) (hS : eps s ≤ pr S)
    (P : I → Fin d → G) (W : Fin e → G) (hj : 1 ≤ j) (h : Family π j l m n d e C) :
    ∃ Q : Initial π j l m n s W P key S, Q.u ≤ C := by
  obtain ⟨r',U,D,hr,hD,hD',hU⟩ := capacities hj h S P W
  have h₀ : eps (1+s*j) ≤ eps 1 * pr S ^ j := by
    rw [Drop.eadd,Drop.emul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eps_pos _).le hS _)
      (eps_pos _).le
  let R := fun u : Fin j → I => (∀ i, S (u i)) ∧ Pass π l m P W U D u
  have hp : eps (1+s*j) ≤ pr R := h₀.trans hU
  let Z := fun x a => S x ∧ R (other a x)
  have hh : eps (s+(1+s*j)) ≤ pr (fun z : I × (Fin j → I) => Z z.1 z.2) := by
    apply Return.join S Z hS
    intro x hx
    apply (hp.trans_eq (Cube.pr_shift_sub R (fun _ => x)).symm).trans
    exact pr_mono fun _ h => ⟨hx,h⟩
  obtain ⟨a,ha⟩ := Return.freeze Z hh
  have he : Fintype.card (Fin j → Idx k) = 2^(k*j) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
  let σ := Fintype.equivFinOfCardEq he
  obtain ⟨c,hc⟩ := Return.pigeon _ (σ ∘ Tests.code key a) ha
  refine ⟨⟨a,σ.symm c,_,r',U,D,hD,hD',hc,fun _ hx => hx.1.1,fun _ hx => hx.1.2.1,
    fun _ hx => (σ.eq_symm_apply).mpr hx.2,fun _ hx => hx.1.2.2⟩,hr⟩

#print axioms first

end Cyclic.Orders.Joint.ScaledPair
end
