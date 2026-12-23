import OrdersFixedWordsFirst

/-! Only defect colours and domain densities enter the selection. -/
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
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

abbrev Colour (n : ℕ) := Idx n × Idx n
def colour (key : I → I → Idx n) (x : Trio I) : Colour n :=
  (key x.1 x.2.1, key (x.1+x.2.1) x.2.2)
def selected (c : Colour n) (x : Trio I) :=
  (D.T x.1 ∧ D.T x.2.1 ∧ D.T x.2.2) ∧ colour key x = c

lemma choose : ∃ c, eps (3*(density j n s)+2*n) ≤ pr (selected D c) := by
  let R (x : Trio I) := D.T x.1 ∧ D.T x.2.1 ∧ D.T x.2.2
  let a := density j n s
  have hR : eps (a+(a+a)) ≤ pr R := by
    rw [Drop.eadd a (a+a),Drop.eadd a a,show pr R = pr D.T * pr (fun y : I × I =>
      D.T y.1 ∧ D.T y.2) from Drop.indep D.T (fun y : I × I => D.T y.1 ∧ D.T y.2),
      Drop.indep D.T D.T]
    exact mul_le_mul D.pop (mul_self_le_mul_self (Drop.epos a).le D.pop)
      (mul_nonneg (Drop.epos _).le (Drop.epos _).le) (Cube.pr_range _).1
  have hi : Fintype.card (Colour n) ≤ 2^(2*n) := by
    simp [Colour,Idx,two_mul,pow_add]
  obtain ⟨c,h⟩ := Drop.freeze R (colour key) hi hR
  rw [show a+(a+a)=3*(density j n s) by unfold a;omega] at h
  exact ⟨c,h⟩


def traces (key : I → I → Idx n) (s : I × I) (x : Trio I) :=
  (key x.1 s.1,key x.2.1 s.2,key x.2.2 (-(s.1+s.2)))

theorem fix_keys {E : Trio I → Prop} (key : I → I → Idx n) (hE : eps k ≤ pr E)
    (s : Fin j → I × I) :
    ∃ z : Trio I, E z ∧ eps (k+(n+(n+n))*j) ≤
      pr (fun x => E x ∧ ∀ i, traces key (s i) x = traces key (s i) z) := by
  let q (x : Trio I) := fun i => traces key (s i) x
  have hi : Fintype.card (Fin j → Idx n × Idx n × Idx n) ≤ 2^((n+(n+n))*j) := by
    simp only [Idx,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,pow_mul,pow_add,le_rfl]
  obtain ⟨v,hv⟩ := Drop.freeze E q hi hE
  obtain ⟨z,hz,hq⟩ := Cube.pr_exists ((Drop.epos _).trans_le hv)
  exact ⟨z,hz,hv.trans (Cube.pr_mono fun x hx =>
    ⟨hx.1,fun i => congrFun (hx.2.trans hq.symm) i⟩)⟩


#print axioms choose
#print axioms fix_keys
end

/-! Keep the shifts, one successful reference and
the common generators. The test is valid on every surviving
triple before imposing further collisions. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

def loss (j n s : ℕ) := (2*j+3)*(3*density j n s+2*n)+(n+(n+n))*j

structure Second (A C : ℕ) where
  c : Colour n
  z : Trio I
  w : Fin j → I × I
  E : Trio I → Prop
  u : I → ℕ
  U : ∀ a, Vec (u a)
  size : ∀ t, u t ≤ C
  pop : eps (loss j n s) ≤ pr E
  ref : selected D c z
  other_ref : ∀ i, selected D c (move z (w i))
  base : ∀ x, E x → selected D c x
  copies : ∀ x, E x → ∀ i, selected D c (move x (w i))
  same : ∀ x, E x → ∀ i, traces key (w i) x = traces key (w i) z
  test : ∀ x, E x → Pass A m (three P) (Fin.append W D.U) (U (total x))
    (fun i => move x (w i))

theorem second (hj : 1 ≤ j) (h : Family j A m (r+r+r) (d+D.u) C) :
    Nonempty (Second D A C) := by
  obtain ⟨c,hc⟩ := choose D
  obtain ⟨u,U,w,E,hu,hE,ht⟩ := NearFour.Three.freeze_shifts hj h
    (show 1 ≤ 3*density j n s+2*n by unfold density;omega) (selected D c) hc
    (three P) (Fin.append W D.U)
  obtain ⟨z,hz,hg⟩ := fix_keys key hE w
  obtain ⟨hr,hw,_⟩ := ht z hz
  exact ⟨⟨c,z,w,_,u,U,hu,hg,hr,hw,fun x hx => (ht x hx.1).1,
    fun x hx => (ht x hx.1).2.1,fun _ hx => hx.2,fun x hx => (ht x hx.1).2.2⟩⟩

#print axioms second
end

end Cyclic.Orders.Joint.Tests
end
