import OrdersChartQuant

/-! Compare the two slope laws of a given sparse pair model.
The hidden row scalar, the matrix, and the intercept all work
on one further subdomain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Rectify (Within Long Admissible)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Cyclic.Orders.Joint.Plane (Both represents slant diff)
open Catalogue (Edge Pair Index rate)
open Cube (pr)
variable [NeZero p] {Z : ZMod p → Vec r}
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop} {J m : ℕ}
    {P : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → G}
    {U V : ZMod p → Coeff r → G}
    {F Y : ZMod p → Coeff r →+ G} {ref : Coeff r → ZMod p}

namespace Data
variable {v w : ℕ} (A : Data n (laterBase w) C Z)

set_option maxHeartbeats 2500000 in
theorem common_model (hz : Lifts n Z) (hst : StableGrid n Z)
    (hC : (laterBase w)^7 ≤ C) (hw : 2*(v+4*n)+3 ≤ w)
    (h : represents π m A.fine A.coarse P f F Y U V) (hp : eps v ≤ pr P)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(1040706*w+12) ∧
    ∃ a : Coeff r →+ (Fin r → G), ∃ b : Coeff r → Fin r → G,
    ∃ E₁ : ZMod p × ZMod p → Prop, (∀ z, E₁ z → P z) ∧
      eps (1040746*w+13+(2*(v+4*n)+1)) ≤ pr E₁ ∧
      ∀ s t, E₁ (s,t) → Close (bundle π A.weight) (2^(1500000*w+m+50))
        (q • A.pack (F s) - (a (A.fine s) + b (A.coarse s))) := by
  obtain ⟨P₁,P₂,h₁,h₂,hp'⟩ := marked_pair hz hst hp
  let E₀ := fun z : ZMod p × ZMod p => P z ∧ P₁ z.1 ∧ P₂ z.2
  have h₀ : represents π m A.fine A.coarse E₀ f F Y U V := fun s t he => h s t he.1
  obtain ⟨ref,hr,hμ⟩ := Plane.partners A.coarse hp'
  let D := fun s => eps (2*(v+4*n)+1) ≤ pr (Both E₀ A.coarse ref s)
  have hD (s) (hs : D s) : P₁ s := by
    obtain ⟨t,ht⟩ := Cube.pr_exists (lt_of_lt_of_le (eps_pos _) hs)
    exact ht.1.2.1
  have hx : marked Z n D := fun s hs s' hs' => h₁ _ (hD _ hs) _ (hD _ hs')
  have hd : r ≤ 2^w := hz.size.trans (le_trans (by omega : n ≤ w) Nat.lt_two_pow_self.le)
  have hk : 1000*r ≤ laterBase w := Catalogue.large (n:=94*w) hz.size (by omega)
  have hn : 2^n ≤ laterBase w := Nat.pow_le_pow_right (by decide) (by omega : n ≤ 94*w)
  obtain ⟨q,hq,hq',a,b,he⟩ := A.comparison (D:=D) (by omega) hd hC hk hn h₀ hr
    (fun _ _ _ ht _ ht' => h₂ _ ht.1.2.2 _ ht'.1.2.2)
    hx hμ (fun _ h => h) hdiv hl hL
  let G₀ := fun s => Close (bundle π A.weight) (2^(1500000*w+m+50))
    (q • A.pack (F s) - (a (A.fine s) + b (A.coarse s)))
  let E₁ := fun z : ZMod p × ZMod p => (D z.1 ∧ G₀ z.1) ∧ Both E₀ A.coarse ref z.1 z.2
  refine ⟨q,hq,hq',a,b,E₁,fun z hz => hz.2.1.1,?_,fun _ _ hz => hz.1.2⟩
  have hd' (s) (hs : D s ∧ G₀ s) : eps (2*(v+4*n)+1) ≤ pr (fun t => E₁ (s,t)) :=
    hs.1.trans (Cube.pr_mono (fun t ht => ⟨hs,ht⟩))
  rw [show eps (1040746*w+13+(2*(v+4*n)+1)) = eps (1040746*w+13)*eps (2*(v+4*n)+1) by
    rw [eps,eps,eps,pow_add _ (1040746*w+13),div_mul_div_comm,one_mul]]
  exact (mul_le_mul_of_nonneg_right he (eps_pos _).le).trans
    (Cube.pr_partial (fun s => D s ∧ G₀ s) (fun s t => E₁ (s,t)) hd')

#print axioms common_model
end Data
end Cyclic.Orders.Joint.Chart
end
