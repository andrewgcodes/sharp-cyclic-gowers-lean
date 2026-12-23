import OrdersLayersCochainDefs
import OrdersPromoteShort
import OrdersNetworkUses

/-! Short-sum alphabets, provenance, and uniform bit and cost budgets
for the two applications of the global metric theorem. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Moves
open Finset Coefficients
open scoped Classical
set_option autoImplicit false
variable {A G F n C t : ℕ} {V : Type} [AddCommGroup V]

def width (A n : ℕ) := (n+2)*A
def bits (A G n : ℕ) := (width A n)^G
def provenance (A t : ℕ) := t*(A*2+t+1)+t
def charge (A F t : ℕ) := (t+1)*A + (t+1+2)^F*A + A

lemma width_ge (ha : 1 ≤ A) (hn : 2 ≤ n) : 2 ≤ width A n :=
  (show 2 ≤ n+2 by omega).trans (Nat.le_mul_of_pos_right _ ha)

lemma short_alphabet (S : Finset V) (hS : S.card ≤ 2^n) (A : ℕ) :
    ∃ D : Finset V, D.card ≤ 2^(width A n) ∧
      (∀ x, ShortSum (S : Set V) A x → x ∈ D) ∧ ∀ x ∈ D, Uses (A*2) S x := by
  obtain ⟨U,hU,h⟩ := ShortSum.alphabet S A
  have hc : 2*S.card+1 ≤ 2^(n+2) := by
    rw [pow_add]
    have : 1 ≤ 2^n := Nat.one_le_two_pow
    norm_num
    omega
  refine ⟨U.filter (ShortSum (S : Set V) A), (card_filter_le _ _).trans
    (hU.trans ((Nat.pow_le_pow_left hc A).trans_eq (pow_mul 2 (n+2) A).symm)),
    fun x hx => mem_filter.mpr ⟨h _ hx,hx⟩,?_⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := (mem_filter.mp hx).2
  have ht (i) : Uses 1 S (w i) := by
    rcases hw i with he | he | he
    · rw [he]; exact Uses.zero _ _
    · exact Uses.mem he
    simpa only [neg_neg] using (Uses.mem (D := S) he).neg
  simpa only [card_univ,Fintype.card_fin] using
    (Uses.sum univ (f := w) fun i _ => ht i)

private def Low (f : ℕ → ℕ) := ∃ c : ℕ, ∀ n, 2 ≤ n → f n ≤ n^c
private lemma const (a : ℕ) : Low (fun _ => a) :=
  ⟨a,fun _ hn => (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hn _)⟩
private lemma ident : Low (fun n => n) := ⟨1,by simp⟩

private lemma Low.add {f g : ℕ → ℕ} (hf : Low f) (hg : Low g) :
    Low (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b + 1,?_⟩
  intro n hn
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hn)
  rw [mul_two]
  exact Nat.add_le_add ((ha n hn).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    ((hb n hn).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

private lemma Low.mul {f g : ℕ → ℕ} (hf : Low f) (hg : Low g) :
    Low (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun n hn => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha n hn) (hb n hn)

private lemma Low.pow {f : ℕ → ℕ} (hf : Low f) (r : ℕ) : Low (fun n => f n ^ r) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*r,fun n hn => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ha n hn) _

structure Bounds (A F t L : ℕ) : Prop where
  base : t ≤ L
  source : provenance A t ≤ L
  error : charge A F t ≤ L

theorem budget (A G F : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ A ≤ C ∧
    ∀ {n : ℕ}, 2 ≤ n → Bounds A F (bits A G n) (n^C) := by
  have t : Low (bits A G) := ((ident.add (const 2)).mul (const A)).pow G
  have p : Low (fun n => provenance A (bits A G n)) :=
    (t.mul (((const (A*2)).add t).add (const 1))).add t
  have q : Low (fun n => charge A F (bits A G n)) :=
    (((t.add (const 1)).mul (const A)).add
      ((((t.add (const 1)).add (const 2)).pow F).mul (const A))).add (const A)
  obtain ⟨c,he⟩ := (t.add p).add q
  refine ⟨c+A+1,by omega,by omega,?_⟩
  intro n hn
  have h := (he n hn).trans (Nat.pow_le_pow_right (by omega) (show c ≤ c+A+1 by omega))
  dsimp only at h
  constructor <;> omega

lemma Bounds.transfer [Module ℚ V] {S U : Finset V} {x : V}
    (h : Bounds A F t C) (hs : ∀ y ∈ U, Uses (A*2) S y) (hx : Uses t U x) : Uses C S x :=
  (hx.bind hs).mono h.source

#print axioms short_alphabet
#print axioms budget
#print axioms Bounds.transfer
end Cyclic.Orders.Agreement.Moves
end
