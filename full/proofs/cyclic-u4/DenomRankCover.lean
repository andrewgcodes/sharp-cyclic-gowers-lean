import DenomRankAnchors

/-! Model selection with a common error list P. Only the new columns
are indexed by the individual model and cube position. -/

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

def extra (C L : ℕ) := C*(L*512)^2
def height (C n : ℕ) := 2+(n*512)^C+extra C n

theorem extra_le (C : ℕ) (h : L ≤ n) : extra C L ≤ height C n :=
  (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.mul_le_mul_right 512 h) 2)).trans
    (Nat.le_add_left _ _)

theorem cover (hex : ExactBound C) {S : Finset V}
    (q : H → V) (A : H → Prop) (ha : ∀ x, A x → q x ∈ S) (hs : S.card ≤ 2^n)
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hLn : L ≤ n) (hk : 2 ≤ K) (hkl : K ≤ 2^L)
    {φ : Character V} {P : Fin d → V} (hc : Detects φ S P n (height C n)) (v : ℤ) :
    ∃ Y : Finset (Fin (extra C L) → V), len Y ≤ K^(countLoss C) ∧
      pr (fun x => (A x ∧ Scalar.rich (obs φ q n d (height C n)) v K x) ∧
        ∀ W ∈ Y, ¬ RBox (modelBits n d (height C n)) (Fin.append P W) (q x)) ≤ 1/K^16 := by
  let r := height C n
  let f := obs φ q n d r
  let B := fun x => A x ∧ Scalar.rich f v K x
  let hit := fun (x : H) (W : Fin (extra C L) → V) => RBox (modelBits n d r) (Fin.append P W) (q x)
  have hp : 0 < K := by linarith
  have hstep (U : H → Prop) (hu : ∀ x, U x → B x) (hU : size H/K^16 < num U) :
      ∃ W, True ∧ size H/K^(512*C) ≤ num (fun x => U x ∧ hit x W) := by
    have he := rich_count f v hk (fun x hx => (hu x hx).2) hU.le
    have hn' : n ≤ n*512 := by omega
    have hm := hn.trans hn'
    have ht : 2 ≤ K^512 := hk.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K)
        (by decide : 1 ≤ 512))
    have hl : K^512 ≤ 2^(L*512) := by rw [pow_mul]; exact pow_le_pow_left₀ hp.le hkl _
    have hsym : Cyclic.symbols U f ≤ 2^(n*512) :=
      (obs_symbols (fun x hx => ha x (hu x hx).1)).trans
        (hs.trans (Nat.pow_le_pow_right (by decide) hn'))
    obtain ⟨e,hh,Z,T,hT,hZ⟩ := integers hex U f (n*512) (L*512) (K^512) hm
      (by omega) (Nat.mul_le_mul_right _ hLn) ht hl hsym he
    have hr : (n*512)^C ≤ r := by unfold r height; omega
    obtain ⟨W,hW⟩ := transfer (show 2 ≤ r by unfold r height; omega)
      hc q T (fun x hx => ha x (hu x (hZ x hx).1).1) hh (extra_le C hLn)
      (U := Z) (fun x hx => (hZ x hx).2.mono hr)
    rw [← pow_mul] at hT
    refine ⟨W,trivial,hT.trans ?_⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨(hZ x hx).1,hW x hx⟩
  obtain ⟨Y,hy,_,ht⟩ := greedy_cover B hit (fun _ => True) (size H/K^16) (K^(512*C))
    (div_nonneg (size_nonneg _) (by positivity)) (by positivity) hstep
  refine ⟨Y,hy.trans ?_,?_⟩
  · rw [countLoss,pow_succ]
    have hm := one_le_pow₀ (by linarith : 1 ≤ K) (n := 512*C)
    linarith only [hm,mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^(512*C))]
  · rw [pr_le,div_mul_eq_mul_div,one_mul]
    exact ht

theorem simultaneous (hex : ExactBound C) {S : Finset V}
    (q : H → V) (A : H → Prop) (ha : ∀ x, A x → q x ∈ S) (hs : S.card ≤ 2^n)
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hLn : L ≤ n) (hk : 2 ≤ K) (hkl : K ≤ 2^L)
    {φ : Character V} {P : Fin d → V} (hc : Detects φ S P n (height C n)) (v : ℤ)
    (E : Box H → Prop) (he : 1/K^11 ≤ pr E)
    (hu : ∀ u, E u → internal A u ∧ delta (obs φ q n d (height C n)) u = v) :
    ∃ W : Idx → Fin (extra C L) → V, 1/K^(familyLoss C) ≤ pr (fun u =>
      E u ∧ ∀ i, RBox (modelBits n d (height C n)) (Fin.append P (W i)) (q (vertex i u))) := by
  choose Y hy ht using fun i => cover hex q A ha hs hn hL hLn hk hkl hc (carry i v)
  let f := obs φ q n d (height C n)
  let hit := fun i (W : Fin (extra C L) → V) u =>
    RBox (modelBits n d (height C n)) (Fin.append P W) (q (vertex i u))
  apply popular_tuples E Y hit hk he hy
  intro i
  let B := fun x => (A x ∧ Scalar.rich f (carry i v) K x) ∧
    ∀ W ∈ Y i, ¬ RBox (modelBits n d (height C n)) (Fin.append P W) (q x)
  have h₁ : pr (fun u => B (vertex i u)) ≤ 1/K^16 := by
    rw [pr_vertex]
    exact ht i
  have h₂ := rare_at f v hk i
  have h₃ := (union_bound _ _).trans (add_le_add h₂ h₁)
  rw [show (1:ℝ)/K^16+1/K^16 = 2/K^16 by ring] at h₃
  apply le_trans _ h₃
  apply pr_mono
  rintro u ⟨hE,hmiss⟩
  obtain ⟨hu',hv⟩ := hu u hE
  by_cases h : Scalar.rich f (carry i v) K (vertex i u)
  · exact Or.inr ⟨⟨hu' i,h⟩,fun W hw hx => hmiss ⟨W,hw,hx⟩⟩
  · exact Or.inl ⟨hv,h⟩

#print axioms cover
#print axioms simultaneous

end Cyclic.Denom.Rank
end
