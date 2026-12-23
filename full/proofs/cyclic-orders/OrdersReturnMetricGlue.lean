import OrdersReturnMetricBottom
import OrdersOrderedMetricTransfer
import OrdersOrderedTransfer

/-! Package one more prefix variable. Agreement is exact on selected
indices. All bounded-length extensions use the same signed alphabet,
including when the corresponding first label is inactive. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

variable {U : Type} [AddCommGroup U] [Module ℚ U]

lemma candidates (C : Balls V) (hn : 1 ≤ n) {T : Tab (m+1) r H U} (hT : B (m+1) r n T)
    (M : H → U →ₗ[ℚ] V) (Ω : Steps (m+1) H → H → Prop)
    (S : H → Prop) (F : H → Tab m (r+1) H V) (hs : eps n ≤ pr S)
    (hf : ∀ t, S t → Table m (r+1) n (n*L) (C.near n) (F t))
    (h : ∀ t, S t → eps n ≤ pr (Ordered.Fits (slice T t) M (slice Ω t) (F t))) :
    eps (stepCost m*n) ≤ pr (fun q : H × H × H =>
      S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1+q.2.1-q.2.2) ∧
      Err m (r+1) (stepCost m*n) (C.near (stepCost m*n))
        (F q.1+F q.2.1-F q.2.2-F (q.1+q.2.1-q.2.2))) := by
  obtain ⟨_,P,_,hp⟩ := B_succ.mp (hT.mono (show n ≤ 2*n by omega))
  choose i hi using hp
  let R := fun t y => S t ∧ Ordered.Fits (slice T t) M (slice Ω t) (F t) y
  have hr : eps (2*n) ≤ pr (fun z : H × Steps m H × H => R z.1 z.2) := by
    rw [two_mul]
    exact join S R hs (fun t ht => (h t ht).trans (pr_mono fun _ hz => ⟨ht,hz⟩))
  have hc := many_quads i R (by omega) hr
  have hw : stepCost m*n = restrictCost m*(24*n)+24*n := by unfold stepCost; ring
  refine (eps_le (show 12*(2*n) ≤ stepCost m*n by omega)).trans (hc.trans (pr_mono ?_))
  rintro ⟨t,u,v⟩ ⟨he,ha⟩
  let w := t + u - v
  obtain ⟨y,ht,hu,hv,hb⟩ := Cube.pr_exists ((eps_pos _).trans_le ha)
  refine ⟨ht.1,hu.1,hv.1,hb.1,?_⟩
  have hD : E m r (24*n) (slice T t + slice T u - slice T v - slice T w) := by
    have hh := (hi t u).sub (hi v w)
    change i t u = i v w at he
    rw [he,sub_sub_sub_cancel_right,show v+w = t+u by unfold w; abel,
      sub_sub_sub_cancel_right,sub_add_eq_sub_sub] at hh
    exact hh.mono (by omega)
  have b := table_bounds (H := H) C m (r+1) L
  have hB := b.mono (b.sub (b.sub (b.add (hf t ht.1) (hf u hu.1)) (hf v hv.1))
    (hf w hb.1)) (by omega : n+n+n+n ≤ 24*n)
  refine (err_bounds C _ _).mono (Table.promote M (by omega) hB hD ?_) (by omega)
  refine (eps_le (by omega : 12*(2*n) ≤ 24*n)).trans (ha.trans (pr_mono ?_))
  intro z hz x p
  obtain ⟨⟨_,_,h1⟩,⟨_,_,h2⟩,⟨_,_,h3⟩,⟨_,_,h4⟩⟩ := hz
  simp only [Pi.sub_apply,Pi.add_apply,map_sub,map_add]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (h1 x p) (h2 x p))
    (h3 x p)) (h4 x p)

lemma join_prefix (C : Balls V) (hn : 1 ≤ n) {T : Tab (m+1) r H U} (hT : B (m+1) r n T)
    (M : H → U →ₗ[ℚ] V) (Ω : Steps (m+1) H → H → Prop)
    (S : H → Prop) (F : H → Tab m (r+1) H V) (hs : eps n ≤ pr S)
    (hf : ∀ t, S t → Table m (r+1) n (n*L) (C.near n) (F t))
    (h : ∀ t, S t → eps n ≤ pr (Ordered.Fits (slice T t) M (slice Ω t) (F t)))
    (P : Finset V) (hP : ∀ t, S t → ∀ p x z, F t p x z ∈ alphabet P (m+1)) :
    ∃ G : Tab (m+1) (r+1) H V,
      Table (m+1) (r+1) (glueCost m*n) (glueCost m*n*L) (C.near (glueCost m*n)) G ∧
      eps (glueCost m*n) ≤ pr (Ordered.Fits T M Ω G) ∧
      ∀ p x z, G p x z ∈ alphabet P (m+1+1) := by
  have hj : n ≤ stepCost m*n := by rw [stepCost,add_mul]; omega
  have b := table_bounds (H := H) C m (r+1) L
  obtain ⟨G,hg,ha,hc⟩ := Table.extend (by omega : 1 ≤ stepCost m*n) S F
    (fun t ht => b.mono (hf t ht) hj) (candidates C hn hT M Ω S F hs hf h)
  rw [glueCost,add_mul,one_mul,mul_assoc]
  refine ⟨G,(table_bounds C (m+1) (r+1) L).mono hg (Nat.le_add_right _ _),?_,?_⟩
  · rw [← pr_cons_pair]
    refine join _ (fun t => Ordered.Fits (slice T t) M (slice Ω t) (slice G t)) ha ?_
    intro t ht
    rw [ht.2]
    exact h t ht.1
  · intro p x z
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := hc (p 0)
    have hh := congrFun (congrFun (congrFun he (Fin.tail p)) x) z
    simp only [slice,Fin.cons_self_tail,Pi.add_apply,Pi.sub_apply] at hh
    rw [hh]
    exact alphabet_step (hP a ha _ _ _) (hP b hb _ _ _) (hP c hc _ _ _)

#print axioms join_prefix
end Cyclic.Orders.Return.Metric
end
