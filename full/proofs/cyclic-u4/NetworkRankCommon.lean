import NetworkRankPair

/-! Sharp rank for the one-input step: the common list uses only
100000(1+d)² columns. Neither the density nor the tag cost changes. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects)
open Common RankBound
variable {e : ℕ} {K : ℝ}

theorem common_input_rank_explicit [Module ℚ V] (hrad : Gowers.Rank.Radial) (hn : 2 ≤ n) (hk : 2 ≤ K) (hd : d ≤ n) (he : e ≤ n)
    (B : H → H → V) (F : Finset (H → V)) (A : Finset V)
    (ha : A.card ≤ 2^n) (hb : ∀ a x, B a x ∈ A) (hF : len F ≤ K)
    (hrow : ∀ a b, ∃ p ∈ F, len (values (B a + B b - B (a+b) - p)) ≤ K)
    (hB : ∀ a, ∃ (U : Fin d → V) (b : H → Vec d) (t : H → V),
      (∀ x, Small (2^n) (b x)) ∧ len (values t) ≤ K ∧ ∀ x, B a x = ev U (b x) + t x)
    (hf : ∀ p ∈ F, ∃ (G : Fin e → V) (f : H → Vec e) (t : H → V),
      (∀ x, Small (2^n) (f x)) ∧ len (values t) ≤ K ∧ len (defects f) ≤ K ∧
        ∀ x, p x = ev G (f x) + t x) :
    ∃ (S : H → Prop) (T : H → Vec e) (k : ℕ) (W : Fin k → V) (L : Finset V),
      size H / K^2 ≤ num S ∧ (∀ x, Small (2^n) (T x)) ∧ len (defects T) ≤ K ∧
      len (values T + values T) ≤ len (values T) * K ∧
      k ≤ 100000*(1+d)^2 ∧ L.card ≤ 2^(finalBits n) ∧
      ∀ a, S a → ∃ (P : Fin e → V) (u w : H → V), (∀ j, P j ∈ L) ∧
        len (values u) ≤ K^5 ∧ ∀ x, Box (2^(finalBits n)) W (w x) ∧
          B a x = ev P (T x) + w x + u x := by
  choose U b t ht using hB
  obtain ⟨k,W,E,hk',hE,hg⟩ := global_rank hrad hn hd ha U
  obtain ⟨b₀,p,hp,S,hs,hsp⟩ := fixed_label hk B F hF hrow E hE
  obtain ⟨G,f,z,hf',hz,hdef,heq⟩ := hf p hp
  refine ⟨S,f,k,W,columns A n,hs,hf',hdef,doubling hdef,hk',(columns_bound ha hn).trans (Nat.pow_le_pow_right (by decide) (final_ge n)),?_⟩
  intro a ha'
  obtain ⟨h₀,h₁⟩ := hsp a ha'
  have hcoords (i : H) : Coords n K (B i) (U i) (b i) (t i) := ht i
  have hp' : Coords n K p G f z := ⟨hf',hz,heq⟩
  exact one_pair_rank hn he (hg a b₀ h₀) (hb a) (hb b₀) (hb (a+b₀))
    (hcoords a) (hcoords b₀) (hcoords (a+b₀)) hp' h₁


theorem common_input_rank (hrad : Gowers.Rank.Radial) :
    ∃ C : ℕ, ∀ {H V : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H] [Module ℚ V]
      {n d e : ℕ} {K : ℝ}, 2 ≤ n → 2 ≤ K → d ≤ n → e ≤ n →
    ∀ (B : H → H → V) (F : Finset (H → V)) (A : Finset V),
    A.card ≤ 2^n → (∀ a x, B a x ∈ A) → len F ≤ K →
    (∀ a b, ∃ p ∈ F, len (values (B a + B b - B (a+b) - p)) ≤ K) →
    (∀ a, ∃ (U : Fin d → V) (b : H → Vec d) (t : H → V),
      (∀ x, Small (2^n) (b x)) ∧ len (values t) ≤ K ∧ ∀ x, B a x = ev U (b x) + t x) →
    (∀ p ∈ F, ∃ (G : Fin e → V) (f : H → Vec e) (t : H → V),
      (∀ x, Small (2^n) (f x)) ∧ len (values t) ≤ K ∧ len (defects f) ≤ K ∧
        ∀ x, p x = ev G (f x) + t x) →
    ∃ (S : H → Prop) (T : H → Vec e) (k : ℕ) (W : Fin k → V) (L : Finset V),
      size H / K^2 ≤ num S ∧ (∀ x, Small (2^n) (T x)) ∧ len (defects T) ≤ K ∧
      len (values T + values T) ≤ len (values T) * K ∧
      k ≤ 100000*(1+d)^2 ∧ L.card ≤ 2^((n^C)) ∧
      ∀ a, S a → ∃ (P : Fin e → V) (u w : H → V), (∀ j, P j ∈ L) ∧
        len (values u) ≤ K^5 ∧ ∀ x, Box (2^((n^C))) W (w x) ∧
          B a x = ev P (T x) + w x + u x := by
  refine ⟨16*42*25*9*7*6+1,?_⟩
  intro H V _ _ _ _ n d e K hn hk hd he B F A ha hb hF hrow hB hf
  have h : n^(16*42*25*9*7*6+1) = finalBits n := by
    rw [pow_succ]
    simp only [pow_mul,finalBits,rankBits,liftBits]
  rw [h]
  exact common_input_rank_explicit hrad hn hk hd he B F A ha hb hF hrow hB hf

#print axioms common_input_rank_explicit
#print axioms common_input_rank

end Cyclic.Network
end
