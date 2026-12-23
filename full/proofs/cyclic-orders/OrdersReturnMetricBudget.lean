import OrdersReturnMetricBundle
import OrdersReturnChain

/-! Polynomial accounting for the shift step. The tag and density
multipliers depend only on arity and the fixed induction constant. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Denom.Exact
variable {c : ℕ}

def prep (m L : ℕ) :=
  L + cross m*L + cross m*L*L + (L+1)*(cross m*L) + (L^5+1)^17 * 3^(m+1)

def origin (m L : ℕ) := 3^(m+1)*(L^5 + 3^(m+1)+1)+3^(m+1)
def cap (m c L : ℕ) := prep m L ^ c
def room (m c L : ℕ) :=
  cap m c L * prep m L + cap m c L * (origin m L + cap m c L + 1) + cap m c L + L

def rate (m c : ℕ) := finishCost m * (c * cross m)

lemma cross_pos (m : ℕ) : 1 ≤ cross m := Nat.mul_pos (transCost_pos _) (by decide)

lemma room_estimates (hn : 2 ≤ n) (hl : n ≤ L) (hc : 1 ≤ c) :
    L ≤ prep m L ∧ cross m*n ≤ prep m L ∧ cross m*n*L ≤ prep m L ∧
      (L+1)*(cross m*n) ≤ prep m L ∧ cap m c L ≤ room m c L ∧
      cap m c L * prep m L ≤ room m c L ∧
      cap m c L * (origin m L + cap m c L + 1) + cap m c L ≤ room m c L ∧
      L ≤ room m c L ∧ n ≤ cross m*n ∧ cross m*n ≤ c*(cross m*n) := by
  have h := Nat.mul_le_mul_left (cross m) hl
  have h' := Nat.mul_le_mul_right L h
  have h'' := Nat.mul_le_mul_left (L+1) h
  have h₁ := Nat.le_mul_of_pos_left n (cross_pos m)
  have h₂ := Nat.le_mul_of_pos_left (cross m*n) hc
  unfold room prep
  omega

lemma budget (m c : ℕ) : Growth (fun L => out m (c*(cross m*L)) (room m c L)) := by
  have h := Growth.base
  have u := Growth.const 1
  have a := Growth.const (3^(m+1))
  have w := (Growth.const (cross m)).mul h
  have t : Growth (prep m) := (((h.add w).add (w.mul h)).add ((h.add u).mul w)).add
    ((((h.pow 5).add u).pow 17).mul a)
  have b : Growth (origin m) := (a.mul (((h.pow 5).add a).add u)).add a
  have v : Growth (cap m c) := t.pow c
  have r : Growth (room m c) := (((v.mul t).add (v.mul ((b.add v).add u))).add v).add h
  exact ((Growth.const 4).mul r).add
    ((r.add u).mul ((Growth.const (finishCost m)).mul ((Growth.const c).mul w)))

lemma out_mono {i j : ℕ} (h : i ≤ j) (m q : ℕ) : out m i q ≤ out m j q :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _

omit [Module ℚ V] in
lemma alphabet_mem {A : Finset V} {x : V} (hx : x ∈ A) (k : ℕ) : x ∈ alphabet A k := by
  induction k with
  | zero => exact hx
  | succ k ih => simpa only [sub_self,zero_add] using alphabet_step ih ih ih

lemma controlled_alphabet (m : ℕ) (hL : 2 ≤ L) {A : Finset V} (hA : A.card ≤ 2^L) :
    ∃ D : Finset V, (∀ v, Uses (L^5) A v → v ∈ D) ∧
      (alphabet D (m+1)).card ≤ 2^prep m L ∧
      ∀ v ∈ alphabet D (m+1), Uses (origin m L) A v := by
  have hl : L ≤ L^5 := Nat.le_self_pow (by decide) _
  obtain ⟨J,hj,hJ⟩ := Uses.alphabet (hL.trans hl) (hA.trans (Nat.pow_le_pow_right (by decide) hl))
  let D := J.filter (Uses (L^5) A)
  refine ⟨D,fun v hv => mem_filter.mpr ⟨hJ _ hv,hv⟩,?_,?_⟩
  · have hd : D.card ≤ 2^((L^5+1)^17) := (card_filter_le _ _).trans hj
    apply (alphabet_card D (m+1)).trans ((Nat.pow_le_pow_left hd _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  intro v hv
  obtain ⟨P,hP,hv'⟩ := alphabet_signed hv
  have huh : Uses (3^(m+1)) D v := ⟨_,le_rfl,P,hP,hv'.rational.mono (Nat.zero_le _)⟩
  exact huh.bind (fun _ h => (mem_filter.mp h).2)

#print axioms controlled_alphabet
#print axioms budget
end Cyclic.Orders.Return.Metric
end
