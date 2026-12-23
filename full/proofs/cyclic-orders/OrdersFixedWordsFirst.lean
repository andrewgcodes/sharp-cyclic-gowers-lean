import OrdersBottomAxesCompare

/-! A simultaneous selection depending only on the
row domain, private generators and defect indices. The number of
partners is a parameter, independent of the word budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tests
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr pr_mono)
open Ordered (Idx)
open NearFour (Vec)
open NearFour.Three (Pass Family box_add box_sub box_neg)
open Drop (Trio total move)
open Replicas (three)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [AddCommGroup I] [Fintype I]
    {l n k d r e A m j s C b : ℕ} {W : Vec d} {U : Vec r}

section
def other (a : Fin j → I) (x : I) := a - fun _ => x

def code (key : I → I → Idx n) (a : Fin j → I) (x : I) (i : Fin j) :=
  key x (other a x i)

def density (j n s : ℕ) := s+(1+s*j)+n*j

structure First (j k m s : ℕ) (W : Vec d) (P : I → Vec r) (key : I → I → Idx n)
    (S : I → Prop) where
  a : Fin j → I
  c : Fin j → Idx n
  T : I → Prop
  u : ℕ
  U : Vec u
  pop : eps (density j n s) ≤ pr T
  valid : ∀ x, T x → S x
  live : ∀ x, T x → ∀ i, S (other a x i)
  same : ∀ x, T x → code key a x = c
  test : ∀ x, T x → Pass k m P W U (other a x)

theorem first (key : I → I → Idx n) (S : I → Prop) (hS : eps s ≤ pr S)
    (P : I → Vec r) (W : Vec d) (hj : 1 ≤ j) (h : Family j k m r d C) :
    ∃ D : First j k m s W P key S, D.u ≤ C := by
  obtain ⟨r,U,hr,hU⟩ := NearFour.Three.capacities hj h S P W
  have h₀ : eps (1+s*j) ≤ eps 1 * pr S ^ j := by
    rw [Drop.eadd,Drop.emul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eps_pos _).le hS _)
      (eps_pos _).le
  let R := fun u : Fin j → I => (∀ i, S (u i)) ∧ Pass k m P W U u
  have hp : eps (1+s*j) ≤ pr R := h₀.trans hU
  let Z := fun x a => S x ∧ R (other a x)
  have hh : eps (s+(1+s*j)) ≤ pr (fun z : I × (Fin j → I) => Z z.1 z.2) := by
    apply Return.join S Z hS
    intro x hx
    apply (hp.trans_eq (Cube.pr_shift_sub R (fun _ => x)).symm).trans
    exact pr_mono fun _ h => ⟨hx,h⟩
  obtain ⟨a,ha⟩ := Return.freeze Z hh
  have he : Fintype.card (Fin j → Idx n) = 2^(n*j) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
  let σ := Fintype.equivFinOfCardEq he
  obtain ⟨c,hc⟩ := Return.pigeon _ (σ ∘ code key a) ha
  refine ⟨⟨a,σ.symm c,_,r,U,hc,fun _ hx => hx.1.1,fun _ hx => hx.1.2.1,
    fun _ hx => (σ.eq_symm_apply).mpr hx.2,fun _ hx => hx.1.2.2⟩,hr⟩

#print axioms first
end

end Cyclic.Orders.Joint.Tests
end
