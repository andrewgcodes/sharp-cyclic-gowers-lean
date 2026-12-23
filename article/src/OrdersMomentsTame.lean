import OrdersMomentsPropagate
import OrdersMomentsFrequent

/-! Uniform propagation for all the frequent split patterns of a dictionary.
The threshold precedes the actual dictionary and all retained rows. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Propagate
open Sharp (eps)
variable {k e d L M : ℕ} {H : Type} [AddCommGroup H]

lemma dict_image {F : Fin d → H → ℝ} (hd : d ≤ L) (hf : ∀ j, NP e L (F j)) :
    Dict e L (univ.image F) := by
  refine ⟨card_image_le.trans (by simpa using hd),?_⟩
  intro f h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact hf _

lemma dict_union {U D : Finset (H → ℝ)} (hu : Dict e L U) (hd : Dict e M D) :
    Dict e (L+M) (U ∪ D) := by
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add hu.1 hd.1),?_⟩
  intro f hf
  rcases mem_union.mp hf with h|h
  · exact (hu.2 _ h).mono (by omega)
  · exact (hd.2 _ h).mono (by omega)

lemma mass_rate : Rate massBits :=
  Rate.self.add ((Rate.const 3).mul (((Rate.self.add (.const 2)).mul Rate.self).mul Rate.self))

def testBudget (r e n L j d : ℕ) :=
  r + (j + (d + (L + (extensionSize n e + r)))) + (d + (j + n^e + L + r)) + 2

lemma test_rate (e n : ℕ) {r : ℕ → ℕ} (hr : Rate r) :
    Rate (fun L => testBudget (r L) e n L (L+(L+L)) L) := by
  have ht := Rate.self.add (Rate.self.add Rate.self)
  exact ((hr.add (ht.add (Rate.self.add (Rate.self.add ((Rate.const _).add hr))))).add
    (Rate.self.add (((ht.add (.const _)).add Rate.self).add hr))).add (.const 2)

lemma Tame.mono {F : Fin d → H → ℝ} {w : Moments.Row d} {D : Finset (H → ℝ)}
    (ht : Tame e L F D w) (h : L ≤ M) : Tame e M F D w :=
  fun c => N.mono (ht c) h

set_option maxHeartbeats 600000 in
theorem tame (e k a b : ℕ) (he : 1 ≤ e) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
      ∀ {d : ℕ} {F : Fin d → Domain p a b → ℝ}, d ≤ L → (∀ j, NP e L (F j)) →
      ∃ D, Dict (e-1) (L^C) D ∧ ∀ {J : Type} [Fintype J], Fintype.card J ≤ L+(L+L) →
        ∀ {w}, Frequent e k L J F w → Tame e (L^C) F D w := by
  obtain ⟨r,hr,hier⟩ := hierarchy e he
  obtain ⟨u,hu,hprop⟩ := propagation_all (e-1) (e+1)
  obtain ⟨v,hv,hcomp⟩ := compression (e-1)
  let n := (k+2)*e
  let A := fun L => L + (n*(1+(e+1)) + (e+1)*(e+1))
  let M := fun L => massBits L + (k+2) + (L+(L+L) + (L+(L+(A L)^r)))
  let R := fun L => ((M L)^u)^v
  have ha : Rate A := Rate.self.add (.const _)
  have hm : Rate M := (mass_rate.add (.const _)).add
    ((Rate.self.add (Rate.self.add Rate.self)).add (Rate.self.add (Rate.self.add (ha.pow r))))
  have hs : Rate R := (hm.pow u).pow v
  obtain ⟨C,hC,hb⟩ := ((hs.add hs).add (test_rate e n ((Rate.const e).add hs)))
  refine ⟨C,hC,?_⟩
  intro L hL
  have hA : L ≤ A L := Nat.le_add_right _ _
  have hAr : A L ≤ (A L)^r := le_pow hr
  have hm' : M L = massBits L + (k+2) + (L+(L+L)+(L+(L+(A L)^r))) := rfl
  have hM : 2 ≤ M L := by omega
  have hMu : M L ≤ (M L)^u := le_pow hu
  have hR : (M L)^u ≤ R L := le_pow hv
  have hn : 1 ≤ n := by unfold n; exact Nat.mul_pos (by omega) he
  have h₁ : n*(1+(e+1)) ≤ 2^(A L) := (show _ ≤ A L by unfold A;omega).trans (le_two _)
  have h₂ : (e+1)*(e+1) ≤ 2^(A L) := (show _ ≤ A L by unfold A;omega).trans (le_two _)
  have h₃ : (e+1)*n ≤ 2^(A L) :=
    (by rw [mul_comm]; exact (Nat.mul_le_mul_left _ (by omega)).trans h₁)
  have hC' := hb L hL
  dsimp only at hC'
  obtain ⟨P,hP⟩ := hprop (M L) hM
  refine ⟨P,?_⟩
  intro p _ hp d F hd hf
  let H := Domain p a b
  let dec : DecidableEq (Domain p a b → ℝ) := fun x y => Classical.propDecidable (x=y)
  have hF := dict_image hd hf
  obtain ⟨D,hD,hstep⟩ := hier (hL.trans hA) (hF.mono hA)
  obtain ⟨D',hD',hd',prop⟩ := hP (a := a) hp (hD.mono (by omega : (A L)^r ≤ M L))
  obtain ⟨K,_,hK,comp⟩ := hcomp _ (hM.trans hMu) hd'
  unfold R at hR hC'
  refine ⟨D ∪ K,(dict_union hD hK).mono (by omega),?_⟩
  intro J _ hJ w hw
  obtain ⟨p',z,t,hz,rfl,hfreq⟩ := hw
  change Bounded p' z n L at hz
  have hdom (y : Domain p a b) : p^a • y = 0 := by ext j; simp [nsmul_eq_mul]
  have kill (x : Vars k → H) : p^a • x = 0 := funext fun i => hdom (x i)
  have ht : (probes (Vars k) H).card ≤ M L := by
    refine card_image_le.trans ?_
    simp only [card_univ,Vars,Var,Fintype.card_option,Fintype.card_fin]
    omega
  have hi := fun j => mem_image_of_mem F (mem_univ j)
  have high (q : Params (e+1) (Vars k → H)) :=
    (high_equation hz hstep hi h₁ q).mono
      (show Fintype.card J + (d + (L + (A L)^r)) ≤ M L by omega)
  have hm₀ : eps (M L) ≤ pr (fun x => N (e-1) (M L) D (coords x) (expression p' z F x)) := by
    refine (eps_le (by omega : massBits L ≤ M L)).trans (hfreq.trans (pr_mono ?_))
    intro x hx
    rw [hx]
    exact N.zero
  have hx : ∀ x, N (e-1) ((M L)^u) D' (coords x) (expression p' z F x) :=
    prop kill _ ∅ ht (by simp) _ high hm₀
  have hsmall : e ≤ 2^((M L)^u) := by
    have hw : (e+1)*(e+1) ≤ A L := by unfold A; omega
    exact (show e ≤ (M L)^u by nlinarith only [hw,hMu,hm',hAr, Nat.zero_le (massBits L)]).trans
      (le_two _)
  have htest := test_difference hsmall comp hx
  have hgood := test_to_row hz hstep hi hn h₃ h₂ t (fun h x => htest h t x)
  apply hgood.mono
  unfold testBudget at hC'
  omega

end Reduce
#print axioms Reduce.tame
end Cyclic.Orders.Agreement
end
