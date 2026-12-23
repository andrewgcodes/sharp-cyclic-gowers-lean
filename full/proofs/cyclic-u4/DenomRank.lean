import DenomRankCover

/-! Sharp rank in the bounded-label theorem. The d error columns occur
exactly once. The only new columns come from the eight observed models. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Rank
open Counting Cube Exact
open Partners.Rank (Mixed Individual RowCoverRank RowsRank)
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {a b c d e k L n r s C : ℕ} {K : ℝ}

open Scalar

def newFactor (C : ℕ) := 8*C*512^2
def limit (C n : ℕ) := 2 + (n+8*extra C n) + modelBits n n (height C n) + n

theorem limit_growth (C : ℕ) : Growth (fun n => (limit C n)^33) := by
  have h := Growth.base
  have h₁ := Growth.const 1
  have h₂ := Growth.const 2
  have hm := h.mul (Growth.const 512)
  have he : Growth (extra C) := (Growth.const C).mul (hm.pow 2)
  have hr : Growth (height C) := (h₂.add (hm.pow C)).add he
  have h₅ := hr.pow 5
  have hc : Growth (fun n => countBits n ((height C n)^5) (height C n+1)) :=
    ((hr.add h₁).add h₁).add ((h.add (h₅.add h₂)).mul (hr.add h₁))
  have hs : Growth (fun n => scaleBits n n ((height C n)^5) (height C n+1)) :=
    (((((Growth.const 4).add h).add h).add h₅).add (hr.add h₁)).add hc
  have hb : Growth (fun n => modelBits n n (height C n)) :=
    (((Growth.const 16).mul hs).add h).add ((h₂.mul hs).add h₅)
  exact (((h₂.add (h.add ((Growth.const 8).mul he))).add hb).add h).pow 33

theorem sharp [Module ℚ V] (hex : ExactBound C)
    (A : H → Prop) (q : H → V) (P : Fin d → V)
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hLn : L ≤ n) (hd : d ≤ n) (hk : 2 ≤ K) (hkl : K ≤ 2^L)
    (hs : Cyclic.symbols A q ≤ 2^n) (he : size H^4/K ≤ num (boxed A q n P)) :
    Result A q K (loss C) (d+newFactor C*L^2) ((limit C n)^33) := by
  let S := (univ.filter A).image q
  have hS : S.card ≤ 2^n := hs
  have ha : ∀ x, A x → q x ∈ S := fun x hx =>
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  obtain ⟨φ,v,hc,hφ⟩ := fixed_event hS A q P hk he (height C n)
  obtain ⟨U,hu⟩ := Rank.simultaneous hex q A ha hS hn hL hLn hk hkl hc v _ hφ
    (fun _ h => ⟨h.1.1,h.2⟩)
  let e : Idx ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide)
  let W := fun i => U (e.symm i)
  let E := fun u => (boxed A q n P u ∧ delta (obs φ q n d (height C n)) u = v) ∧
    ∀ i, RBox (modelBits n d (height C n)) (Fin.append P (U i)) (q (vertex i u))
  have h (u) (hE : E u) : internal A u ∧
      (∀ i, RBox (modelBits n d (height C n)) (Fin.append P (Exact.flatten W))
        (q (vertex i u))) ∧ IBox n (Fin.append P (Exact.flatten W)) (delta q u) := by
    refine ⟨hE.1.1.1,?_,left _ hE.1.1.2⟩
    intro i
    apply flatten_right (W := W) (e i)
    simpa only [W,Equiv.symm_apply_apply] using hE.2 i
  have h₁ : 2 ≤ limit C n := by unfold limit; omega
  have h₂ : d+8*extra C L ≤ limit C n := by
    have hh : extra C L ≤ extra C n :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hLn) 2)
    unfold limit
    omega
  have h₃ : modelBits n d (height C n) ≤ limit C n := by
    simp only [limit,modelBits,scaleBits]
    omega
  have h₄ : n ≤ limit C n := by unfold limit; omega
  have hout := common hk hu h h₁ h₂ h₃ h₄
  rw [show newFactor C * L^2 = 8*extra C L by unfold newFactor extra; ring]
  exact hout

theorem box_result (mixed : Mixed) (ind : Individual) (rows : RowsRank) :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n L d : ℕ) (K : ℝ) (P : Fin d → V),
      2 ≤ n → 1 ≤ L → L ≤ n → d ≤ n → 2 ≤ K → K ≤ 2^L → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ num (boxed A q n P) → Result A q K C (d+C*L^2) (n^C) := by
  obtain ⟨r,hex⟩ := exact_rank mixed ind rows
  obtain ⟨C,hC,hfac,hbits⟩ := consolidate (loss r) (newFactor r) (limit_growth r)
  refine ⟨C,?_⟩
  intro H V _ _ _ _ A q n L d K P hn hL hLn hd hk hkl hs he
  exact (sharp hex A q P hn hL hLn hd hk hkl hs he).mono hk hC
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hfac) d) (hbits n hn)

/-- Upper bound in the bounded-label theorem, in binary size parameters. -/
theorem box_error (mixed : Mixed) (ind : Individual) (rows : RowsRank) :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n L d : ℕ) (K : ℝ) (P : Fin d → V),
      2 ≤ n → 1 ≤ L → L ≤ n → d ≤ n → 2 ≤ K → K ≤ 2^L → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ num (fun u : Box H => internal A u ∧
        ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^n) ∧ delta q u = ∑ j, z j • P j) →
      ∃ r ≤ d+C*L^2, ∃ (W : Fin r → V) (S : Finset H), size H/K^C ≤ len S ∧
        ∀ x ∈ S, A x ∧ ∃ z : Fin r → ℤ, (∀ j, (z j).natAbs ≤ 2^(n^C)) ∧
          q x = ∑ j, z j • W j :=
  box_result mixed ind rows

#print axioms limit_growth
#print axioms sharp
#print axioms box_error
end Cyclic.Denom.Rank
end
