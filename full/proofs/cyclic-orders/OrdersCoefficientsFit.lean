import OrdersCoefficientsTags
import OrdersCoefficientsAlphabet
import OrdersReturnFit

/-! Gluing public line constraints into a total ordered chain with a
controlled evaluation alphabet, in the presence of metric errors. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Return (Steps many join batch)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n k s : ℕ} {B : Balls V}
variable {P : Steps (s+1) H → Prop} {f : Steps (s+1) H → V}

lemma lines.slice {R : V → Prop} (h : lines n R P f) (t : H) :
    lines n R (Ordered.slice P t) (Ordered.slice f t) := fun _ _ he => h _ _ (he.cons t)

lemma lines.first {R : V → Prop} (h : lines n R P f) (z : Steps s H) :
    rich n R (fun t => P (Fin.cons t z)) (fun t => f (Fin.cons t z)) := by
  apply h 0 (fun t => Fin.cons t z)
  refine ⟨fun t => Fin.cons_zero _ _,?_⟩
  intro j
  cases j using Fin.cases <;> simp

theorem agreement (hn : 2 ≤ n) (hl : lines n (B.near 1) P f)
    (S : H → Prop) (G : H → Row s H V) (hs : eps n ≤ pr S)
    (hG : ∀ t, S t → chain B s n (G t))
    (ha : ∀ t, S t → eps n ≤ pr (fun z => slice P t z ∧ G t z = slice f t z)) :
    eps (batch s*n) ≤ pr (quad (tag B s (batch s*n)) S G) := by
  let R (z : Steps s H) t := S t ∧ slice P t z ∧ G t z = slice f t z
  have hr : eps (2*n) ≤ pr (fun a : Steps s H × H => R a.1 a.2) := by
    rw [two_mul,← Completion.iso (Equiv.prodComm H (Steps s H))]
    refine join S (fun t z => R z t) hs ?_
    exact fun t ht => (ha t ht).trans (Cube.pr_mono fun _ hz => ⟨ht,hz⟩)
  have hz : eps (4*n) ≤ pr (fun z => eps (4*n) ≤ pr (R z)) := by
    rw [show 4*n = 2*(2*n) by omega]
    exact many R (by omega) hr
  let Q := fun z => quad (B.near 1) (R z) (fun t => slice f t z)
  have hq : eps (36*n) ≤ pr (fun a : (H × H × H) × Steps s H => Q a.2 a.1) := by
    rw [show 36*n = 4*n+8*(4*n) by omega,← Completion.iso (Equiv.prodComm (Steps s H) (H × H × H))]
    exact join _ Q hz (fun z hx => hl.first z (4*n) (by omega) (R z)
      (fun _ hh => hh.2.1) hx)
  have hp := many (fun q z => Q z q) (by omega) hq
  rw [show 2*(36*n) = 72*n by omega] at hp
  have hb : batch s*n = vanishCost s*(72*n) + 72*n := by
    rw [batch,add_mul,mul_assoc]
  refine (eps_le (show 72*n ≤ batch s*n by omega)).trans (hp.trans (Cube.pr_mono ?_))
  rintro ⟨a,b,c⟩ he
  obtain ⟨_,ha,hb',hc,hd,_⟩ := Cube.pr_exists ((eps_pos _).trans_le he)
  refine ⟨ha.1,hb'.1,hc.1,hd.1,?_⟩
  have h := chain_bounds (H := H) B s
  have hg := h.sub (h.sub (h.add (hG a ha.1) (hG b hb'.1)) (hG c hc.1)) (hG (a+b-c) hd.1)
  refine (tag_bounds B s).mono (vanish (h.mono hg (by omega : n+n+n+n ≤ 72*n))
    (by omega) ?_) (by omega)
  apply he.trans (Cube.pr_mono ?_)
  intro z hx
  change R z a ∧ R z b ∧ R z c ∧ R z (a+b-c) ∧ B.near 1
    (slice f a z + slice f b z - slice f c z - slice f (a+b-c) z) at hx
  obtain ⟨h₁,h₂,h₃,h₄,eq⟩ := hx
  simp only [Pi.sub_apply,Pi.add_apply,h₁.2.2,h₂.2.2,h₃.2.2,h₄.2.2]
  exact B.mono (by omega) eq

def Fit (s : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H]
    [Fintype H] [AddCommGroup V] (B : Balls V) (P : Steps s H → Prop)
    (f : Steps s H → V) (L : Finset V),
    eps n ≤ pr P → lines n (B.near 1) P f → (∀ x, P x → f x ∈ L) →
    ∃ G, chain B s (C*n) G ∧ eps (C*n) ≤ pr (fun x => P x ∧ G x = f x) ∧
      ∀ x, G x ∈ alphabet L s

theorem fit (s : ℕ) : Fit s := by
  induction s with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro n hn H V _ _ _ B P f L hp _ hL
    obtain ⟨x,hx⟩ := Cube.pr_exists ((eps_pos _).trans_le hp)
    exact ⟨f,trivial,by simpa using hp,fun y => hL y ((Subsingleton.elim x y) ▸ hx)⟩
  | succ s ih =>
    obtain ⟨c,hc,ih⟩ := ih
    let C := (extendCost*batch s+1)*(c*2)
    have hc' : 0 < c := hc
    refine ⟨C,by change 0 < C; unfold C; positivity,?_⟩
    intro n hn H V _ _ _ B P f L hp hl hL
    let S t := eps (2*n) ≤ pr (slice P t)
    have hs : eps (2*n) ≤ pr S :=
      many (slice P) (by omega) (hp.trans_eq (pr_cons P).symm)
    let j := c*(2*n)
    have hj : 2*n ≤ j := Nat.le_mul_of_pos_left _ hc
    choose! F hF hf hmem using fun t (ht : S t) =>
      ih (by omega : 2 ≤ 2*n) B (slice P t) (slice f t) L ht
        ((hl.slice t).mono (by omega) (fun _ => id) (fun _ => id))
        (fun z hz => hL (Fin.cons t z) hz)
    have hq := agreement (by omega : 2 ≤ j)
      (hl.mono (Q := P) (by omega) (fun _ => id) (fun _ => id)) S F ((eps_le hj).trans hs) hF hf
    have hb : j ≤ batch s*j := Nat.le_mul_of_pos_left _ (by unfold batch; omega)
    obtain ⟨G,hG,hg,hw⟩ := extend (S := S) (F := F) (by omega : 1 ≤ batch s*j)
      (fun t ht => (chain_bounds B s).mono (hF t ht) hb) hq
    have hC : C*n = extendCost*(batch s*j)+j := by unfold C j; ring
    rw [hC]
    refine ⟨G,(chain_bounds B (s+1)).mono hG (by omega),?_,?_⟩
    · rw [← pr_cons]
      refine join _ (fun t z => slice P t z ∧ slice G t z = slice f t z) hg ?_
      intro t ht
      rw [ht.2]
      exact hf t ht.1
    · intro z
      obtain ⟨u,v,w,hu,hv,hw',e⟩ := hw (z 0)
      have he := congrFun e (Fin.tail z)
      simp only [slice,Fin.cons_self_tail,Pi.add_apply,Pi.sub_apply] at he
      rw [he]
      exact alphabet_step (hmem u hu _) (hmem v hv _) (hmem w hw' _)

#print axioms agreement
#print axioms fit
end Cyclic.Orders.Coefficients
end
