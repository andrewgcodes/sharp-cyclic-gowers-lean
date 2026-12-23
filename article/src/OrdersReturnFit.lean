import OrdersReturnTag
import OrdersOrderedAtom

/-! Sparse prefix extension using line energy in place of
a full set of separately Freiman identities. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered
variable {P : Steps (s+1) H → Prop} {f : Steps (s+1) H → V}

def batch (s : ℕ) := vanishCost s * 72 + 72

omit [Module ℚ V] in
theorem agreement_quads (hn : 2 ≤ n) (hl : Lines n P f)
    (S : H → Prop) (G : H → Row s H V) (hs : eps n ≤ pr S)
    (hG : ∀ t, S t → A s n (G t))
    (ha : ∀ t, S t → eps n ≤ pr (fun z => slice P t z ∧ G t z = slice f t z)) :
    eps (batch s*n) ≤ pr (fun q : H × H × H => S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧
      S (q.1+q.2.1-q.2.2) ∧ D s (batch s*n)
        (G q.1 + G q.2.1 - G q.2.2 - G (q.1+q.2.1-q.2.2))) := by
  let R (z : Steps s H) t := S t ∧ slice P t z ∧ G t z = slice f t z
  have hr : eps (2*n) ≤ pr (fun a : Steps s H × H => R a.1 a.2) := by
    rw [two_mul,← Completion.iso (Equiv.prodComm H (Steps s H))]
    refine join S (fun t z => R z t) hs ?_
    exact fun t ht => (ha t ht).trans (pr_mono fun _ hz => ⟨ht,hz⟩)
  have hz : eps (4*n) ≤ pr (fun z => eps (4*n) ≤ pr (R z)) := by
    rw [show 4*n = 2*(2*n) by omega]
    exact many R (by omega) hr
  let Q := fun z => Quad (R z) (fun t => slice f t z)
  have hq : eps (36*n) ≤ pr (fun a : (H × H × H) × Steps s H => Q a.2 a.1) := by
    rw [show 36*n = 4*n+8*(4*n) by omega,← Completion.iso (Equiv.prodComm (Steps s H) (H × H × H))]
    exact join _ Q hz (fun z hx => hl.first z (4*n) (by omega) (R z)
      (fun _ hh => hh.2.1) hx)
  have hp := many (fun q z => Q z q) (by omega) hq
  rw [show 2*(36*n) = 72*n by omega] at hp
  have hb : batch s*n = vanishCost s*(72*n) + 72*n := by
    rw [batch,add_mul,mul_assoc]
  refine (eps_le (show 72*n ≤ batch s*n by omega)).trans (hp.trans (pr_mono ?_))
  rintro ⟨a,b,c⟩ he
  obtain ⟨_,ha,hb',hc,hd,_⟩ := pr_exists ((eps_pos _).trans_le he)
  refine ⟨ha.1,hb'.1,hc.1,hd.1,?_⟩
  have hg := (((hG a ha.1).add (hG b hb'.1)).sub (hG c hc.1)).sub (hG (a+b-c) hd.1)
  refine ((hg.mono (by omega : n+n+n+n ≤ 72*n)).vanish (by omega) ?_).mono (by omega)
  apply he.trans (pr_mono ?_)
  intro z hx
  change R z a ∧ R z b ∧ R z c ∧ R z (a+b-c) ∧
    slice f a z + slice f b z = slice f c z + slice f (a+b-c) z at hx
  obtain ⟨h₁,h₂,h₃,h₄,eq⟩ := hx
  simp only [Pi.sub_apply,Pi.add_apply,h₁.2.2,h₂.2.2,h₃.2.2,h₄.2.2,eq]
  abel

def Extension (s e : ℕ) : Prop :=
  ∀ {l : ℕ}, 1 ≤ l → ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    [Module ℚ V] (S : H → Prop) (F : H → Row s H V), (∀ t, S t → A s l (F t)) →
    eps l ≤ pr (fun q : H × H × H => S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧
      S (q.1+q.2.1-q.2.2) ∧ D s l (F q.1 + F q.2.1 - F q.2.2 - F (q.1+q.2.1-q.2.2))) →
    ∃ G, A (s+1) (e*l) G ∧ eps (e*l) ≤ pr (fun t => S t ∧ slice G t = F t)

def Fits (s : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H]
    [Fintype H] [AddCommGroup V] [Module ℚ V] (P : Steps s H → Prop) (f : Steps s H → V),
    eps n ≤ pr P → Lines n P f →
    ∃ G, A s (C*n) G ∧ eps (C*n) ≤ pr (fun x => P x ∧ G x = f x)

lemma fit_zero : Fits 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n hn H V _ _ _ _ P f hp _
  exact ⟨f,A_zero,by simpa using hp⟩

theorem fit_step {e : ℕ} (ext : Extension s e) (h : Fits s) : Fits (s+1) := by
  obtain ⟨c,hc,ih⟩ := h
  let C := (e*batch s + 1)*(c*2)
  have hc' : 0 < c := hc
  refine ⟨C,by change 0 < C; unfold C; positivity,?_⟩
  intro n hn H V _ _ _ _ P f hp hl
  let S t := eps (2*n) ≤ pr (slice P t)
  have hs : eps (2*n) ≤ pr S :=
    many (slice P) (by omega) (hp.trans_eq (pr_cons P).symm)
  let j := c*(2*n)
  have hj : 2*n ≤ j := Nat.le_mul_of_pos_left _ hc
  choose! F hF hf using fun t (ht : S t) =>
    ih (by omega : 2 ≤ 2*n) (slice P t) (slice f t) ht
      ((hl.slice t).restrict (by omega) (fun _ => id))
  have hq := agreement_quads (by omega : 2 ≤ j)
    (hl.restrict (Q := P) (by omega) (fun _ => id)) S F ((eps_le hj).trans hs) hF hf
  have hb : j ≤ batch s*j := Nat.le_mul_of_pos_left _ (by unfold batch; omega)
  obtain ⟨G,hG,hg⟩ := ext (by omega : 1 ≤ batch s*j) S F
    (fun t ht => (hF t ht).mono hb) hq
  have hC : C*n = e*(batch s*j)+j := by unfold C j; ring
  rw [hC]
  refine ⟨G,hG.mono (by omega),?_⟩
  rw [← pr_cons]
  refine join _ (fun t z => slice P t z ∧ slice G t z = slice f t z) hg ?_
  intro t ht
  rw [ht.2]
  exact hf t ht.1

#print axioms agreement_quads
#print axioms fit_step
end Cyclic.Orders.Return
end
