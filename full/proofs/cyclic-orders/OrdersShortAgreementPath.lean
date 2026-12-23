import OrdersShortAgreementDensity
import OrdersShortAgreementEliminate

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate

def double (T : Finset (X →+ H)) : Finset (X × X →+ H) :=
  T.image (fun t => t.comp (AddMonoidHom.fst X X)) ∪
    T.image (fun t => t.comp (AddMonoidHom.snd X X))

lemma double_card (T : Finset (X →+ H)) : (double T).card ≤ T.card + T.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable {F : Finset (H → ℝ)} {T : Finset (X →+ H)} {S J : Finset H} {W : Finset X}
  {U : X → ℝ} {E : X → Prop}

lemma path_span {x : X} {z : X × X} (h : path E x n z) :
    ∃ W : Finset X, (∀ u ∈ W, E u) ∧ Span W (2^(depth n+2)) x ∧
      ∀ u ∈ W, Span {x,z.1,z.2} (2^(depth n+1)) u := by
  obtain ⟨D,hD,j,hj,h₁,h₂,h₃⟩ := h
  let A : Finset X := {x,z.1,z.2}
  let W : Finset X := {x-D • z.2,z.1,z.1+j • z.2}
  have hd := Nat.mem_divisors.mp hj
  have hj' := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1).trans hD
  have hA : Span A 1 z.2 := .atom (by simp [A])
  refine ⟨W,?_,?_,?_⟩
  · intro u hu
    simp only [W,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
  · have ha : Span W 1 (x-D • z.2) := .atom (by simp [W])
    have hb : Span W 1 z.1 := .atom (by simp [W])
    have hc : Span W 1 (z.1+j • z.2) := .atom (by simp [W])
    have hh := ha.add ((hc.sub hb).smul (D/j))
    rw [add_sub_cancel_left,← mul_smul,Nat.div_mul_cancel hd.1,sub_add_cancel] at hh
    apply hh.mono
    have := Nat.div_le_self D j
    have : 0 < 2^(depth n) := by positivity
    rw [pow_add]
    omega
  · intro u hu
    simp only [W,mem_insert,mem_singleton] at hu
    have ha : Span A 1 x := .atom (by simp [A])
    have hb : Span A 1 z.1 := .atom (by simp [A])
    have hpos : 0 < 2^(depth n) := by positivity
    rw [pow_succ]
    rcases hu with rfl|rfl|rfl
    · exact (ha.sub (hA.smul D)).mono (by omega)
    · exact hb.mono (by omega)
    · exact (hb.add (hA.smul j)).mono (by omega)

lemma along {x : X} (hx : Span W (2^n) x)
    (hstep : ∀ a ∈ W, ∀ y, Span W (2^n+1) y → N e m F S (U y - U (y+a))) :
    N e (n+m) F S (U 0 - U x) := by
  unfold N
  rw [pow_add]
  apply telescope (f := U) hx
  intro y hy a ha
  rcases mem_letters.mp ha with rfl|ha|ha
  · simp only [add_zero,sub_self];exact .nil
  · exact hstep a ha y (hy.mono (Nat.le_succ _))
  have hp := (hstep _ ha _ (hy.add (by simpa using (Span.atom ha).neg : Span W 1 a))).neg
  rw [add_neg_cancel_right,neg_sub] at hp
  exact hp

lemma along_compressed {x : X} (ht : Tower L e F) (hx : Span W (2^n) x)
    (hs : S ⊆ J) (hw : ∀ a ∈ W, ∀ φ ∈ T, Span J (2^k) (φ a))
    (hstep : ∀ a ∈ W, ∀ y, N e m F (S ∪ args T a ∪ args T y) (U y - U (y+a))) :
    N e (n+(m+cost e L (e+(n+1+k)))) F J (U 0 - U x) := by
  apply along hx
  intro a ha y hy
  refine ht.compress ?_ (hstep a ha y)
  intro u hu
  rcases mem_union.mp hu with h|h
  · rcases mem_union.mp h with h|h
    · exact (Span.atom (hs h)).mono Nat.one_le_two_pow
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp h
    exact (hw a ha φ hφ).mono (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨φ,hφ,rfl⟩ := mem_image.mp h
  apply (hy.transfer (φ := φ) (fun b hb => hw b hb φ hφ)).mono
  rw [pow_add,pow_succ]
  exact Nat.mul_le_mul_right _ (by have := Nat.one_le_two_pow (n := n);omega)

def pathCost (e L n m : ℕ) :=
  depth n+2+(m+cost e L (e+(depth n+2+1+(depth n+1))))

theorem at_path (ht : Tower L e F) {x : X} {z : X × X}
    (hz : path E x n z)
    (hstep : ∀ a, E a → ∀ y, N e m F (S ∪ args T a ∪ args T y) (U y - U (y+a))) :
    N e (pathCost e L n m) F (S ∪ args T x ∪ args (double T) z) (U 0 - U x) := by
  obtain ⟨W,he,hx,hw⟩ := path_span hz
  apply along_compressed (T := T) (S := S) (k := depth n+1) ht hx
    (fun _ h => mem_union_left _ (mem_union_left _ h)) _ (fun a ha => hstep a (he _ ha))
  intro u hu φ hφ
  apply ((hw u hu).transfer (φ := φ) (m := 1) ?_).mono (by simp)
  intro b hb
  apply Span.atom
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hφ))
  · exact mem_union_right _ (mem_image.mpr ⟨φ.comp (AddMonoidHom.fst X X),
      mem_union_left _ (mem_image_of_mem _ hφ),rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨φ.comp (AddMonoidHom.snd X X),
      mem_union_right _ (mem_image_of_mem _ hφ),rfl⟩)

end Propagate

end Cyclic.Orders.Agreement
end
