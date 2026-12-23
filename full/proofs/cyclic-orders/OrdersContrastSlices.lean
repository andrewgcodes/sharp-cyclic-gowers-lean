import OrdersContrastPlane

/-! Keep one measured subset in each dense plane, then
freeze the multiplier across the planes. A whole plane is
indexed by one of the three coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts Freiman)
open NearFour.Slope (alt4 Quad)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Rectify (Long)
open Chart (Data marked)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m v b K C : ℕ} [NeZero p]
    {V E G : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {P : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r}


variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma popular (D : X → Y → Prop) (hp : eps n ≤ pr (fun z : X × Y => D z.1 z.2)) :
    eps (n+1) ≤ pr (fun x => eps (n+1) ≤ pr (D x)) := by
  have hh := Catalogue.prune D (eps (n+1)) (eps_pos _).le
  rw [← Ordered.pr_bij (Equiv.prodComm Y X) (fun z : X × Y => D z.1 z.2)] at hp
  have he : eps (n+1)+eps (n+1) = eps n := by
    unfold eps
    rw [pow_succ]
    field_simp
    ring
  have hd := le_trans (le_sub_iff_add_le.mpr (he.le.trans hp)) hh
  have hu := hd.trans (Cube.pr_mono (Q:=fun z : Y × X => eps (n+1) ≤ pr (D z.2))
    (fun _ h => h.1))
  rw [Cube.pr_pair (fun (_ : Y) (x : X) => eps (n+1) ≤ pr (D x)),Law.avg_const] at hu
  exact hu

theorem freeze_planes (D : X → Y → Prop) (Q : X → ℕ → (Y → Prop) → Prop)
    (hp : eps n ≤ pr (fun z : X × Y => D z.1 z.2))
    (h : ∀ x, eps (n+1) ≤ pr (D x) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^m ∧ ∃ T, (∀ y, T y → D x y) ∧ eps b ≤ pr T ∧ Q x q T) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^m ∧ ∃ S : X → Y → Prop, (∀ x y, S x y → D x y) ∧
      eps (n+1+m+b) ≤ pr (fun z : X × Y => S z.1 z.2) ∧
      ∀ x, (∃ y, S x y) → Q x q (S x) := by
  let U := fun x => eps (n+1) ≤ pr (D x)
  have hx (x) (hu : U x) : ∃ j : Fin (2^m), ∃ T, (∀ y, T y → D x y) ∧ eps b ≤ pr T ∧
      Q x (j.val+1) T := by
    obtain ⟨q,hq,hq',T,hT,ht,he⟩ := h x hu
    exact ⟨⟨q-1,by omega⟩,T,hT,ht,by rw [show (⟨q-1,by omega⟩ : Fin (2^m)).val+1=q from Nat.sub_add_cancel hq];exact he⟩
  choose! j T hT ht he using hx
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j:=m) j (popular D hp)
  let W := fun x => j x = i ∧ U x
  let S := fun x y => W x ∧ T x y
  refine ⟨i.val+1,by omega,i.isLt,S,fun x y hs => hT x hs.1.2 y hs.2,?_,?_⟩
  · have hh := Cube.pr_partial W S (b:=eps b) (fun x h =>
      (ht x h.2).trans (Cube.pr_mono fun _ hy => ⟨h,hy⟩))
    apply le_trans _ ((mul_le_mul_of_nonneg_right hi (eps_pos b).le).trans hh)
    rw [eps,pow_add,eps,eps,div_mul_div_comm,one_mul]
  rintro x ⟨y,hw,hy⟩
  have hr := he x hw.2
  rw [hw.1] at hr
  have hs : S x = T x := by funext t;simp [S,hw]
  rwa [hs]

#print axioms freeze_planes
end Cyclic.Orders.Joint.Scale
end
