import OrdersShortAgreementRates
import OrdersShortAgreementDiff

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate

def evals (F : Finset (H → ℝ)) (q : Params k H) : Finset ℝ :=
  (F ×ˢ (univ : Finset (Word k))).image fun p => p.1 (slot p.2 q)

def Chain (e L : ℕ) (F D : Finset (H → ℝ)) :=
  ∀ f ∈ F, ∀ q : Params (e+2) H, Span (evals D q) (2^L) (delta f q.1 q.2)

inductive Tower (L : ℕ) : ℕ → Finset (H → ℝ) → Prop
  | zero {F} (h : ∀ f ∈ F, ∀ x : H, f x = f 0) : Tower L 0 F
  | next {e F D} (lo : Tower L e D) (sub : D ⊆ F) (step : Chain e L F D) : Tower L (e+1) F

variable {S U : Finset H} {F D : Finset (H → ℝ)}

lemma Tower.mono (ht : Tower L e F) (h : L ≤ m) : Tower m e F := by
  induction ht with
  | zero hc => exact .zero hc
  | next _ hs he ih => exact .next ih hs (fun f hf q => (he f hf q).mono (Nat.pow_le_pow_right (by decide) h))

lemma delta_short (he : k ≤ e) {f : H → ℝ} (hf : f ∈ F) {t : Fin k → H}
    (ht : ∀ i, Span S 1 (t i)) : N e k F S (delta f t 0) := by
  have h (w : Word k) : N e 0 F S (f (slot w (t,0))) :=
    N.term hf ((slot_span Span.zero ht w).mono (by simpa using he))
  exact signed_sum h

lemma delta_long {f : H → ℝ} {B : ℕ}
    (htop : ∀ (t : Fin (e+1) → H), (∀ i, Span S 1 (t i)) →
      ∀ x, Span S (2^n) x → N e B F S (delta f t x))
    (hf : f ∈ F) (k : ℕ) (hk : k ≤ e+1)
    (t : Fin k → H) (ht : ∀ i, Span S 1 (t i)) (x : H) (hx : Span S (2^n) x) :
    N e (B+e+(e+1-k)*(n+1)) F S (delta f t x) := by
  induction hk using Nat.decreasingInduction generalizing x with
  | self => exact (htop _ ht _ hx).mono (by omega)
  | of_succ k h ih =>
    let b := B+e+(e+1-(k+1))*(n+1)
    have hl (z) (hz : Span S (2^n) z) (a) (ha : a ∈ letters S) :
        N e b F S (delta f t z - delta f t (z+a)) := by
      have h₁ : Span S 1 a := by
        rcases mem_letters.mp ha with rfl|h|h
        · exact .nil
        · exact .atom h
        · simpa using (Span.atom h).neg
      rw [← delta_cons]
      apply ih _ _ z hz
      intro i
      cases i using Fin.cases with
      | zero => simpa using h₁
      | succ j => simpa using ht j
    have hdiff : N e (n+b) F S (delta f t 0 - delta f t x) := by
      unfold N
      rw [pow_add]
      exact telescope (f := delta f t) hx hl
    have hbase := (delta_short (by omega : k ≤ e) hf ht).mono (by dsimp [b];omega : k ≤ n+b)
    have he : e+1-k = e+1-(k+1)+1 := by omega
    have hp := hbase.sub hdiff
    rw [sub_sub_cancel] at hp
    exact hp.mono (by rw [he,Nat.succ_mul];dsimp [b];omega)

def cost : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | e+1, L, n => L + cost e L (n+(e+2)+1) + (e+1) + (e+2)*(n+1)

lemma cost_rate (e : ℕ) {r s : ℕ → ℕ} (hr : Rate r) (hs : Rate s) :
    Rate (fun L => cost e (r L) (s L)) := by
  induction e generalizing s with
  | zero => exact Rate.const 0
  | succ e ih =>
    exact ((hr.add (ih ((hs.add (.const (e+2))).add (.const 1)))).add (.const (e+1))).add
      ((Rate.const (e+2)).mul (hs.add (.const 1)))

lemma Chain.reduce (h : Chain e L F D)
    (ih : ∀ f ∈ D, ∀ x, Span S (2^n) x → N e m D S (f x)) {f : H → ℝ} (hf : f ∈ F)
    (q : Params (e+2) H) (hq : ∀ w, Span S (2^n) (slot w q)) :
    N e (L+m) D S (delta f q.1 q.2) := by
  unfold N
  rw [pow_add]
  apply (h f hf q).bind
  intro a ha
  obtain ⟨⟨g,w⟩,hp,rfl⟩ := mem_image.mp ha
  exact ih _ (mem_product.mp hp).1 _ (hq w)

theorem Tower.value (ht : Tower L e F) (S : Finset H) (n : ℕ) :
    ∀ f ∈ F, ∀ x, Span S (2^n) x → N e (cost e L n) F S (f x) := by
  induction ht generalizing n with
  | zero hc =>
    intro f hf x _
    rw [hc f hf x]
    exact N.term hf .zero
  | @next e F D hd hs he ih =>
    intro f hf x hx
    have htop (t : Fin (e+2) → H) (ht : ∀ i, Span S 1 (t i)) (z : H)
        (hz : Span S (2^n) z) :
        N (e+1) (L+cost e L (n+(e+2)+1)) F S (delta f t z) := by
      refine (he.reduce (ih (n+(e+2)+1)) hf (t,z) ?_).weaken (Nat.le_succ _) le_rfl hs (Subset.refl _)
      intro w
      apply (slot_span hz ht w).mono
      rw [pow_succ,mul_two,mul_one]
      exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
        ((le_two _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
    have hh := delta_long htop hf 0 (by omega) 0 (fun i => Fin.elim0 i) x hx
    rw [delta_zero] at hh
    exact hh

theorem Tower.compress (ht : Tower L e F) (h : ∀ u ∈ U, Span S (2^n) u)
    {z : ℝ} (hz : N e m F U z) : N e (m+cost e L (e+n)) F S z := by
  apply hz.replace
  intro f hf x hx
  apply ht.value _ _ _ hf
  exact (hx.bind h).mono (by rw [pow_add]; exact Nat.mul_le_mul_right _ (le_two _))

end Propagate

end Cyclic.Orders.Agreement
end
