import PartnersReplace
import ShortIntersection

/-! One application of sparse intersection and one partner removal. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false
open Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n m b k d r : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z Z' : Forms (X d)} {L : Finset V}
  {J₁ J₂ J₃ : Triple H → Map d V} {E : Triple H → Prop}

set_option exponentiation.threshold 1024

theorem step (g : Given n K B S T P W)
    (h : State n K m b R L T U P A₁ A₂ A₃ Z J₁ J₂ J₃ E)
    (hw : ∀ s v M, Network.Box M W v → Network.Box M (U s) v)
    {p : H → V} (he : ∀ t, E t → Three S t ∧ Match K B p t.2.1 t.2.2) :
    ∃ (j : H → H → Map d V) (Z' : Forms (X d)) (F : Triple H → Prop),
      (∀ t, F t → E (turn t)) ∧
      State n K (m^25) (nextBits b) (R^stepLoss) L T U P A₂ A₃ A₁ Z'
        (J₂ ∘ turn) (J₃ ∘ turn) (unary₃ j) F := by
  have hnm := (Nat.le_self_pow (by decide : 270 ≠ 0) n).trans h.height
  have h2 := g.hn.trans hnm
  have hd := g.hd.trans hnm
  have hKR := (pow_ge g.hk (by decide : 1 ≤ 18)).trans h.expense
  have hr := g.hk.trans hKR
  have hs := pow_ge hr (by decide : 1 ≤ stepLoss)
  have h25 := nat_ge h2 (by decide : 1 ≤ 25)
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) h25
  obtain ⟨D,hD⟩ := difference_controls g h.height h.expense he
  let Q := joined Z A₂ A₃ D
  have hQ (y) : Inexpensive (2^m) (R^6) (cloud T) (Q y) := joined_cost h (hD y).1
  have hne : (cloud T).Nonempty := ⟨_,value_mem (Short.rat ∘ T) 0⟩
  have hdbl := g.doubling.trans (mul_le_mul_of_nonneg_right hKR (len_nonneg _))
  obtain ⟨Z',w,F,hZ',hz',hf,hgood⟩ := retain_partner (cloud T) hne hr hdbl E h.mass A₁ Q Z
    (fun a => (h.c₁ a).2) (fun y => (hQ y).2) (h.common.mono hm le_rfl)
    (fun i y => (h.c₁ i).1.inf (hQ y).1 h2 hd)
  refine ⟨fixed J₁ w,Z',F ∘ turn,fun t ht => (hgood _ ht).1, h.height.trans h25,
    h.expense.trans hs,?_,hZ',fun i => (h.c₂ i).mono hm hs,fun i => (h.c₃ i).mono hm hs,
    fun i => (h.c₁ i).mono hm hs,?_⟩
  · rw [Function.comp_def,pr_equiv]
    exact hf
  rw [← first_turn]
  intro t ht
  apply Valid.turn
  suffices hnew : ∀ q, F q → Valid (m^25) (nextBits b) L U P A₁ A₂ A₃ Z'
      (unary₁ (fixed J₁ w)) J₂ J₃ q from hnew _ ht
  rintro ⟨a,x,y⟩ hq
  obtain ⟨ht,ht',hle⟩ := hgood _ hq
  have hy : useful E (x,y,w) := ⟨a,ht,ht'⟩
  refine Valid.replace h2 (h.good _ ht) (h.good _ ht') ((hD _).2 hy) hw hz' ?_
  intro l hl z hz hs
  have hml := h25.trans hl
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hml
  exact split_annihilator (h2.trans hml) (hd.trans hml)
    ((h.c₁ a).1.mono hpow) ((hQ (x,y,w)).1.mono hpow) z
    (Submodule.dualCoannihilator_anti hle hz) hs

#print axioms step


def fullLoss := 18 * stepLoss * stepLoss * stepLoss
def fullHeight (m : ℕ) := ((m^25)^25)^25
def fullBits := nextBits (nextBits (nextBits 5))

lemma fullHeight_ge (m : ℕ) : m ≤ fullHeight m :=
  (Nat.le_self_pow (by decide : 25 ≠ 0) m).trans
    ((Nat.le_self_pow (by decide : 25 ≠ 0) _).trans (Nat.le_self_pow (by decide : 25 ≠ 0) _))

omit [Module ℚ V] in
lemma match_flip {p : H → V} {x y : H} (h : Match K B p x y) : Match K B p y x := by
  unfold Match
  rw [add_comm y x, add_comm (B y)]
  exact h

/-- Section 7.5. At the three steps the selected pairs are (b,c),
(c,a) and (a,b), so only the middle one uses symmetry of the match.
The retained event witnesses all three replacements simultaneously. -/
theorem remove_partners (g : Given n K B S T P W)
    (h : State n K m 5 (K^18) L T U P A₁ A₂ A₃ Z J₁ J₂ J₃ E)
    (hw : ∀ s v M, Network.Box M W v → Network.Box M (U s) v)
    {p q r s : H → V} (he : ∀ t, E t → Frame K B S p q r s t) :
    ∃ (i j l : H → H → Map d V) (Z' : Forms (X d)) (F : Triple H → Prop),
      (∀ t, F t → E t) ∧
      State n K (fullHeight m) fullBits (K^fullLoss) L T U P A₁ A₂ A₃ Z'
        (unary₁ i) (unary₂ j) (unary₃ l) F := by
  obtain ⟨i,Z₁,E₁,he₁,h₁⟩ := step g h hw (p := r)
    (fun t ht => ⟨(he t ht).1,(he t ht).2.2.2.1⟩)
  have ht₁ (t) (ht : E₁ t) : Three S t ∧ Match K B q t.2.1 t.2.2 := by
    have h' := he _ (he₁ t ht)
    exact ⟨⟨h'.1.2.1,h'.1.2.2,h'.1.1⟩,match_flip h'.2.2.1⟩
  obtain ⟨j,Z₂,E₂,he₂,h₂⟩ := step g h₁ hw ht₁
  rw [third_turn] at h₂
  have ht₂ (t) (ht : E₂ t) : Three S t ∧ Match K B p t.2.1 t.2.2 := by
    have h' := he _ (he₁ _ (he₂ t ht))
    exact ⟨⟨h'.1.2.2,h'.1.1,h'.1.2.1⟩,h'.2.1⟩
  obtain ⟨l,Z₃,E₃,he₃,h₃⟩ := step g h₂ hw ht₂
  have hk : (((K^18)^stepLoss)^stepLoss)^stepLoss = K^fullLoss := by
    unfold fullLoss
    rw [pow_mul K _ stepLoss,pow_mul K _ stepLoss,pow_mul K _ stepLoss]
  rw [second_turn,third_turn,hk] at h₃
  exact ⟨i,j,l,Z₃,E₃,fun t ht => he₁ _ (he₂ _ (he₃ t ht)),h₃⟩

#print axioms remove_partners

end Cyclic.Partners
end
