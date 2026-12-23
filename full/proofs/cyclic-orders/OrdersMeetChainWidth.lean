import OrdersMeetChainThree

/-! The estimate for partial tables with the extra rank parameter yields the required scalar growth bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Supply
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}

open Response (Point)
open Denom.Exact (ev IBox)
open Cyclic.Orders.Joint.Packing (Growth)
variable {p d l b : ℕ} [Fact (Nat.Prime p)]
open Gain (Counts Relative rank grow)
variable {C N L : ℕ}

section
def Tables (C t n : ℕ) : Prop :=
  ∀ l ≤ n^2, ∀ d, d*t ≤ n^3 →
  ∀ (A : Corners.Triple (2*2^l) → Prop) (q : Corners.Triple (2*2^l) → ℝ) (P : Fin d → ℝ),
    eps (n+4) ≤ pr A → Window.Lines A q (IBox n P) →
    ∃ (S : Corners.Triple (2*2^l) → Prop) (D : ℕ) (E : ℝ → Prop), (∀ x, S x → A x) ∧
      eps (C*n) ≤ pr S ∧ 1 ≤ D ∧ (∀ x, S x → E (D • q x)) ∧ Relative n (C*n^4) (C*n) P E

theorem table (h : Selected (L+1) N C) (hN : N ≤ t) (ht : 3 ≤ t) (ht' : t ≤ n)
    (hn : n ≤ t^L) :
    Tables (C*3^4) t n := by
  intro l hl d hd A q P hA hq
  have h₁ : n ≤ 3*n := by omega
  obtain ⟨E,hE,hμ⟩ := h hN (by omega) (ht'.trans h₁)
    (show 3*n ≤ t^(L+1) by rw [pow_succ'];exact Nat.mul_le_mul ht hn)
    (hl.trans (Nat.pow_le_pow_left h₁ _)) (hd.trans (Nat.pow_le_pow_left h₁ _)) h₁ P A q
    ((eps_le (show n+4 ≤ 3*n by omega)).trans hA) (Total.hereditary A q P hq)
  refine ⟨fun x => A x ∧ E (q x),1,E,fun _ hx => hx.1,?_,le_rfl,
    fun _ hx => by rw [one_smul]; exact hx.2,?_⟩
  · rw [← mul_assoc] at hμ
    exact (eps_le (Nat.mul_le_mul_right n (Nat.mul_le_mul_left C (by decide)))).trans hμ
  apply Spread.relative
  exact hE.mono h₁ (le_of_eq (by ring))

theorem counts (h : Tables C t n) (hn : 1 ≤ n) (ht : 2 ≤ t) (hs : s ≤ n) (hl : l ≤ n^2)
    (hd : d*t ≤ n^3) (hb : b ≤ n) :
    Counts s l d b (rank C n) n (C*n) := by
  intro A q P hp hR
  have hh : Window.Lines A q (IBox n P) :=
    fun i x y u v hx hy hu hv he hq => (hR i x y u v hx hy hu hv he hq).mono hb
  obtain ⟨S,D,E,hS,hμ,hD,hq,hE⟩ := h l hl d hd A q P
    ((eps_le (by omega : s+4 ≤ n+4)).trans hp) hh
  exact ⟨S,D,E,hS,hμ,hD,hq,grow hE (Gain.price hn ((Nat.le_mul_of_pos_right d (by omega)).trans hd))⟩


theorem supply (L : ℕ) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {t n : ℕ}, N ≤ t → 2 ≤ t → t ≤ n → n ≤ t^L → Tables C t n := by
  obtain ⟨N,C,hC,h⟩ := three (L+1)
  exact ⟨C*3^4,max N 3,Nat.mul_pos hC (by decide),fun {_ _} hN _ ht hn =>
    table h (le_of_max_le_left hN) (le_of_max_le_right hN) ht hn⟩

#print axioms supply
#print axioms counts
end

/-! At exponent b at least three, the initial rank
times t fits in the cube of the working scale. Both terms of
the actual width are estimated separately. -/
section
lemma width (ht : 1 ≤ t) (hb : 3 ≤ b) (m r R : ℕ) :
    ((1+m*t^b+m*t^b)*(3*(r*t^(b+1)))+2*(R*t^(2*b+2)))*t ≤
      ((1+m+m)*(3*r)+2*R)*(t^b)^3 := by
  have h₁ : (1+m*t^b+m*t^b) ≤ (1+m+m)*t^b := by
    have h := Nat.one_le_pow b t ht
    rw [add_mul,add_mul,one_mul]
    omega
  have h₂ : t^(b+1)*t ≤ (t^b)^2 := by
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right ht (by omega)
  have h₃ : t^(2*b+2)*t ≤ (t^b)^3 := by
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right ht (by omega)
  rw [show ((1+m*t^b+m*t^b)*(3*(r*t^(b+1)))+2*(R*t^(2*b+2)))*t =
      (1+m*t^b+m*t^b)*(3*(r*(t^(b+1)*t)))+2*(R*(t^(2*b+2)*t)) by ring]
  apply (Nat.add_le_add (Nat.mul_le_mul h₁ (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left r h₂))) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left R h₃))).trans_eq
  ring

lemma room {m c r R e J v w s : ℕ} (ht : 1 ≤ t) (hb : 3 ≤ b)
    (h : Gain.allowance m c r R e J v w ≤ s) :
    ((1+m*t^b+m*t^b)*(3*(r*t^(b+1)))+2*(R*t^(2*b+2)))*t ≤ (s*t^b)^3 := by
  have hs : (1+m+m)*(3*r)+2*R ≤ s := by unfold Gain.allowance at h;omega
  exact (width ht hb m r R).trans ((Nat.mul_le_mul_right _ (hs.trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) s))).trans_eq (mul_pow s (t^b) 3).symm)

#print axioms width
#print axioms room
end

end Cyclic.Orders.Joint.Supply
end
