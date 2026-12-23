import OrdersMomentsFlagCover

/-! First choose a pattern with many basepoints for each edge. Then
freeze one pattern on many edges. Neither step requires disjointness. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Patch
open CenterGuard
variable {p m r n : ℕ} {B : ℝ}

lemma select {I Y : Type} [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y]
    (P : I → Y → Prop) {a b : ℕ} (hI : Fintype.card I = 2^b)
    (h : eps a ≤ Cube.pr (fun x => ∃ i, P i x)) :
    ∃ i, eps (a+b) ≤ Cube.pr (P i) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => Cube.pr (P i)) univ_nonempty
  have hs := h.trans (Cube.pr_union_bound (P := P) (fun j => hi j (mem_univ _)))
  rw [Counting.size,hI,Nat.cast_pow,Nat.cast_ofNat] at hs
  refine ⟨i,?_⟩
  rw [eps,pow_add,← div_div,div_le_iff₀' (by positivity)]
  exact hs

def bits (r m : ℕ) := 6*m*2^r

variable [Fact (Nat.Prime p)]

theorem choose_pattern (hn : 2 ≤ n) (hm : m ≤ n) (hp : 2^(4*(n+r)) ≤ p)
    (hb : 32 ≤ B) (hb' : (2:ℝ)^(4*(n+r)) ≤ B)
    (U : Fin m → ZMod p) (E : X p r → Prop) (he : eps n ≤ Cube.pr E) :
    ∃ c : Pattern r m, eps (n+bits r m) ≤
      Cube.pr (fun h => E h ∧ eps (1+bits r m) ≤ Cube.pr (core (masks U B c) h)) := by
  have hcard : Fintype.card (Pattern r m) = 2^bits r m := patterns _ _
  have hs (h : X p r) : ∃ c : Pattern r m, eps (1+bits r m) ≤ Cube.pr (core (masks U B c) h) :=
    select (fun c => core (masks U B c) h) hcard
      ((by norm_num [eps] : eps 1 ≤ 1/2).trans (cover hn hm hp U h hb hb'))
  refine select (fun c h => E h ∧ eps (1+bits r m) ≤ Cube.pr (core (masks U B c) h)) hcard
    (he.trans (Cube.pr_mono ?_))
  intro h hh
  obtain ⟨c,hc⟩ := hs h
  exact ⟨c,hh,hc⟩

def loss (r : ℕ) := 6*2^r + 4*r + 10

lemma estimates (hn : 2 ≤ n) (hm : m ≤ n) (r : ℕ) :
    1 ≤ loss r ∧ 5 ≤ loss r*n ∧ 4*(n+r) ≤ loss r*n ∧ r+1+n ≤ loss r*n ∧
      n+bits r m ≤ loss r*n ∧ 1+bits r m ≤ loss r*n := by
  unfold bits loss
  have h₂ := Nat.mul_le_mul_right (2^r) hm
  have h₃ : r ≤ r*n := Nat.le_mul_of_pos_right _ (by omega)
  have h₄ : 0 ≤ n*2^r := Nat.zero_le _
  constructor
  · omega
  constructor
  · nlinarith only [hn,h₃,h₄,Nat.zero_le r]
  constructor
  · nlinarith only [hn,h₃,h₄,Nat.zero_le r]
  constructor
  · nlinarith only [hn,h₃,h₄,Nat.zero_le r]
  constructor <;> nlinarith only [hn,h₂,h₃,Nat.zero_le r]

#print axioms choose_pattern
end Patch
end Cyclic.Orders.Flag
end
