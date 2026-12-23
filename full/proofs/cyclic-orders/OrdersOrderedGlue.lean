import OrdersOrderedQuad
import OrdersOrderedPromotion
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Cube
variable [AddCommGroup H] [Fintype H] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]

def Fits (T : Tab m r H U) (N : H → U →ₗ[ℚ] V) (Ω : (Fin m → H) → H → Prop)
    (F : Tab m (r+1) H V) (y : (Fin m → H) × H) :=
  Ω y.1 y.2 ∧ ∀ x z, F y.1 x (Fin.cons y.2 z) = N y.2 (T y.1 x z)

def stepCost (m : ℕ) := 24*restrictCost m + 24
def glueCost (m : ℕ) := extendCost * stepCost m + 1

theorem glue_candidates (hl : 1 ≤ l) {T : Tab (m+1) r H U} (hT : B (m+1) r l T)
    (N : H → U →ₗ[ℚ] V) (Ω : (Fin (m+1) → H) → H → Prop)
    (S : H → Prop) (F : H → Tab m (r+1) H V) (hs : eps l ≤ pr S)
    (hf : ∀ t, S t → B m (r+1) l (F t))
    (h : ∀ t, S t → eps l ≤ pr (Fits (slice T t) N (slice Ω t) (F t))) :
    eps (stepCost m*l) ≤ pr (fun q : H × H × H =>
      S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1+q.2.1-q.2.2) ∧
      E m (r+1) (stepCost m*l) (F q.1+F q.2.1-F q.2.2-F (q.1+q.2.1-q.2.2))) := by
  obtain ⟨_,P,_,hp⟩ := B_succ.mp (hT.mono (show l ≤ 2*l by omega))
  choose k hk using hp
  let R := fun t y => S t ∧ Fits (slice T t) N (slice Ω t) (F t) y
  have hr : eps (2*l) ≤ pr (fun z : H × (Fin m → H) × H => R z.1 z.2) := by
    rw [two_mul,eps_add']
    apply (mul_le_mul_of_nonneg_right hs (eps_pos _).le).trans
    apply pr_partial S R
    intro t ht
    simpa only [R,ht,true_and] using h _ ht
  have hc := many_quads k R (by omega) hr
  have hw : stepCost m*l = restrictCost m*(24*l)+24*l := by unfold stepCost; ring
  apply (eps_le (show 12*(2*l) ≤ stepCost m*l by omega)).trans
  apply hc.trans
  apply pr_mono
  rintro ⟨t,u,v⟩ ⟨he,ha⟩
  let w := t + u - v
  obtain ⟨y,ht,hu,hv,hb⟩ := pr_exists ((eps_pos _).trans_le ha)
  refine ⟨ht.1,hu.1,hv.1,hb.1,?_⟩
  have hD : E m r (24*l) (slice T t + slice T u - slice T v - slice T w) := by
    have hh := (hk t u).sub (hk v w)
    change k t u = k v w at he
    rw [he,sub_sub_sub_cancel_right, show v+w = t+u by unfold w;abel] at hh
    rw [sub_sub_sub_cancel_right] at hh
    rw [← sub_add_eq_sub_sub]
    exact hh.mono (by omega)
  have hB : B m (r+1) (24*l) (F t + F u - F v - F w) :=
    ((((hf t ht.1).add (hf u hu.1)).sub (hf v hv.1)).sub (hf w hb.1)).mono (by omega)
  apply E.mono (B.promote N (by omega) hB hD ?_) (by omega)
  apply (eps_le (by omega : 12*(2*l) ≤ 24*l)).trans
  refine ha.trans (pr_mono ?_)
  intro z hz x p
  obtain ⟨⟨_,_,h1⟩,⟨_,_,h2⟩,⟨_,_,h3⟩,⟨_,_,h4⟩⟩ := hz
  simp only [Pi.sub_apply,Pi.add_apply,map_sub,map_add]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (h1 x p) (h2 x p))
    (h3 x p)) (h4 x p)

theorem glue_fits (hl : 1 ≤ l) {T : Tab (m+1) r H U} (hT : B (m+1) r l T)
    (N : H → U →ₗ[ℚ] V) (Ω : (Fin (m+1) → H) → H → Prop)
    (S : H → Prop) (F : H → Tab m (r+1) H V) (hs : eps l ≤ pr S)
    (hf : ∀ t, S t → B m (r+1) l (F t))
    (h : ∀ t, S t → eps l ≤ pr (Fits (slice T t) N (slice Ω t) (F t))) :
    ∃ G : Tab (m+1) (r+1) H V, B (m+1) (r+1) (glueCost m*l) G ∧
      eps (glueCost m*l) ≤ pr (Fits T N Ω G) := by
  have hj : l ≤ stepCost m*l := by
    rw [stepCost,add_mul]
    omega
  obtain ⟨G,hg,ha⟩ := B.extend (by omega : 1 ≤ stepCost m*l) S F
    (fun t ht => (hf t ht).mono hj) (glue_candidates hl hT N Ω S F hs hf h)
  rw [glueCost,add_mul,one_mul,mul_assoc]
  refine ⟨G,hg.mono (Nat.le_add_right _ _),?_⟩
  rw [eps_add',← pr_cons_pair]
  apply (mul_le_mul_of_nonneg_right ha (eps_pos _).le).trans
  apply pr_partial _ (fun t => Fits (slice T t) N (slice Ω t) (slice G t))
  intro t ht
  rw [ht.2]
  exact h _ ht.1

end Cyclic.Orders.Ordered
end
