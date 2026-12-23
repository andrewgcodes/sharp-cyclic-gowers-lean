import OrdersFibreDilate
import OrdersNetworkLift
import OrdersPartnersAlphabet

/-! Small tags are counted before the dilation is chosen. A separate
budget, allowed to depend on the dilation, controls the rank and
metric accuracy. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

variable {r a c : ℕ}

def cells (a c n : ℕ) := rowCells (2^(a*n)) (2^(c*(n+n)))
def mult (a c n : ℕ) := 2 * cells a c n
def steps (a c n : ℕ) := a*n+a*n+c*(n+n)+2
def rank (a c n : ℕ) := (coverWidth (steps a c n) n)^c
def sizeBound (a c j n : ℕ) :=
  let k := rank a c n
  let i := steps a c n
  rowBits (n^a) k (n^j) i (coverBits i n k) (coverCost i k)

lemma mult_bits (a c n : ℕ) : mult a c n < 2^steps a c n := by
  unfold mult cells rowCells steps
  rw [← pow_add,← pow_add,Nat.mul_comm,← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma cells_pos (a c n : ℕ) : 0 < cells a c n := by unfold cells rowCells; positivity

lemma steps_growth (a c : ℕ) : Growth (steps a c) := by
  have h := (Growth.const a).mul Growth.base
  exact ((h.add h).add ((Growth.const c).mul (Growth.base.add Growth.base))).add (Growth.const 2)

lemma rank_growth (a c : ℕ) : Growth (rank a c) := by
  have hn := Growth.base.add Growth.base
  have hh := ((Growth.const 5).mul (steps_growth a c)).add (Growth.const 3)
  exact (((((hn.add hh).add (Growth.const 1)).pow 17).add hn).pow c)

lemma mult_mod (a c : ℕ) : Moderate (mult a c) :=
  let h := Moderate.two ((Growth.const a).mul Growth.base)
  (Moderate.const 2).mul ((h.mul h).mul
    (Moderate.two ((Growth.const c).mul (Growth.base.add Growth.base))))

lemma size_growth (a c j : ℕ) : Growth (sizeBound a c j) := by
  have hk := rank_growth a c
  have hi := steps_growth a c
  have one := Growth.const 1
  have v := (Growth.const 5).mul hi
  have w := v.add one
  have hs := (hk.mul ((((Growth.base.add Growth.base).add (v.add (Growth.const 3))).add hk).add one)).add hk
  have ht := w.add (hk.mul (((w.add w).add w).add (Growth.const 2)))
  exact row_bits_growth (Growth.base.pow a) hk (Growth.base.pow j) hi hs ht

def First (B : Balls V) (D : Finset V) (F : (Fin r → H) → V) (h : Fin r) (L : ℕ) :=
  ∃ (k : ℕ) (P : Fin k → V) (U : (Fin r → H) → V), k ≤ L ∧
    (∀ i, Uses L D (P i)) ∧ (∀ x, Uses L D (U x)) ∧
    ∀ x u v, Close B P L (Cube.defect (line (F-U) h x) u v)

omit [Module ℚ V] in
lemma paste {F : (Fin r → H) → V} {h : Fin r} {P : Fin k → V} {L : ℕ}
    (hk : k ≤ L) (hP : ∀ i, Uses L D (P i))
    (hrow : ∀ x, ∃ U : H → V, (∀ y, Uses L D (U y)) ∧
      ∀ u v, Close B P L (Cube.defect (line F h x - U) u v)) :
    First B D F h L := by
  choose U hu he using hrow
  let T := fun x : Fin r → H => U (Function.update x h 0) (x h)
  refine ⟨k,P,T,hk,hP,fun x => hu _ _,fun x u v => ?_⟩
  have hl : line (F-T) h x = line F h (Function.update x h 0) - U (Function.update x h 0) := by
    ext z
    simp [line,T]
  rw [hl]
  exact he _ _ _

def cutoff (a c j n : ℕ) :=
  2^(n^50) + 2^(n^j) + (cells a c n)^iterations
    (carry (n^a) (mult a c n) (2^(n^a)) (rank a c n)) + 1

lemma first_bound (a c : ℕ) :
    ∃ j R : ℕ, 1 ≤ R ∧ ∀ n : ℕ, 2 ≤ n →
      let d := n^a
      let m := mult a c n
      let k := rank a c n
      let w := coverBits (steps a c n) n k
      det d m (2^d) k + carry d m (2^d) k + coeff d m (2^d) k ≤ 2^(n^j) ∧
      k + w + sizeBound a c j n ≤ n^R := by
  have hk := rank_growth a c
  obtain ⟨j,hj⟩ := (proj_growth (Growth.base.pow a) (mult_mod a c) hk).exp_bound
  have hs := ((Growth.const 5).mul (steps_growth a c)).add (Growth.const 3)
  have hw := (hk.mul ((((Growth.base.add Growth.base).add hs).add hk).add (Growth.const 1))).add hk
  obtain ⟨R,hR⟩ := (hk.add hw).add (size_growth a c j)
  refine ⟨j,R+1,by omega,fun n hn => ⟨hj n hn,?_⟩⟩
  exact (hR n hn).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

theorem first_axis (r : ℕ) (hr : 1 ≤ r) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ n : ℕ, 2 ≤ n → ∃ N : ℕ,
      ∀ {p e : ℕ} [Fact (Nat.Prime p)], N ≤ p →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
      (∀ x : H, p^e • x = 0) → ∀ (B : Balls V), Short.Lift.Stable B →
      ∀ (D : Finset V), D.card ≤ 2^n → ∀ F : (Fin r → H) → V, Partial B D F →
      ∀ h : Fin r, First B D F h (n^R) := by
  obtain ⟨a,_,h₁⟩ := metric_lift
  obtain ⟨c,h₂⟩ := prepare (bounded_alphabet r hr)
  obtain ⟨j,R,hR,hlim⟩ := first_bound a c
  refine ⟨R,hR,fun n hn => ⟨cutoff a c j n,?_⟩⟩
  intro p e hp hlarge H V _ _ _ _ hann B hB D hD F hf h
  have hp' := hp.out
  obtain ⟨hj,hL⟩ := hlim n hn
  unfold cutoff at hlarge
  obtain ⟨P,v,hP,hv,hd⟩ := h₂ hn (mult_bits a c n) B hB D hD F hf h
  have h₀ : rank a c n ≤ n^R := by omega
  have h₃ : coverBits (steps a c n) n (rank a c n) ≤ n^R := by omega
  refine paste (P := P) h₀ (fun i => (hP i).mono h₃) ?_
  intro x
  have hu : LiftInfo B D (line F h x) (n^a) (2^(a*n)) := by
    obtain ⟨W,A,z,T,he,hW,hA,hz,hi,_,hcard,hT⟩ :=
      h₁ hn hp' (by omega) hann B hB D hD (line F h x) (hf h x)
    refine ⟨W,A,z,T,he,by simpa only [mul_one] using hW,hA,?_,hi,hcard,hT⟩
    intro u i
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hz _ _
  have hh (u : H) : Thick B (coverCost (steps a c n) (rank a c n)) (RBox (rank a c n) P)
      (dil (mult a c n) (line F h x) u - line v h x u) := by
    rw [← line_dilate]
    exact hd _
  have hv' := (cnt_pre (Function.update x h) v).trans hv
  have hlarge' : (cells a c n)^iterations
      (carry (n^a) (mult a c n) (2^(n^a)) (rank a c n)) < p := (Nat.le_add_left _ _).trans_lt (Nat.lt_of_succ_le hlarge)
  obtain ⟨U,hU,hdef⟩ := row hp' hann hB le_rfl (cells_pos a c n) (mult_bits a c n)
    hj ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans_lt (Nat.lt_of_succ_le hlarge))) hlarge' _ hu P hP (line v h x) hv' hh
  have hsize : sizeBound a c j n ≤ n^R := by omega
  exact ⟨U,fun u => (hU u).mono hsize, fun u w => (hdef u w).mono hsize⟩

#print axioms first_axis
end Coarse
end Cyclic.Orders.Agreement
end
