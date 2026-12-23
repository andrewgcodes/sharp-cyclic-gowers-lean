import NetworkDilationCover
import NetworkDilationRemainder

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable [Module ℚ V] {c : ℕ}

def dilationBits (n c : ℕ) :=
  1 + ((2000000*n+2000000*n)+(rowLoss n c+((n+n)+(n+n))))
def multiplier (n c : ℕ) := 2^dilationBits n c
def rank (n c : ℕ) := cubeRank n (dilationBits n c) c
def goodRange (n c : ℕ) :=
  rowRange (liftRank n) (rank n c) (multiplier n c) (liftSize n)
    (cubeSide n (dilationBits n c) c) (liftTags n)
def allRange (n c : ℕ) := extendRange (2^n) (rowLoss n c) (goodRange n c) (rank n c)
def detLimit (n c : ℕ) := rowDet (liftRank n) (multiplier n c) (liftSize n)
def intervalLimit (n c : ℕ) := rowCells (liftTags n) (cubeTags n c) ^
  iterations (rowCarry (liftRank n) (multiplier n c) (liftSize n))
def initialLimit (n c : ℕ) :=
  max (max (2^(n^50)) (2^rowLoss n c)) (max (detLimit n c) (intervalLimit n c))

lemma cells_eq (n c : ℕ) : 2 * rowCells (liftTags n) (cubeTags n c) = multiplier n c := by
  unfold multiplier dilationBits rowCells liftTags cubeTags
  simp only [pow_add,pow_one]

lemma pad (h : k ≤ d) (v : Vec k) (hv : Small m v) :
    ∃ w : Vec d, Small m w ∧ ∀ i, w (Fin.castLEEmb h i) = v i := by
  let e := Fin.castLEEmb h
  refine ⟨Function.extend e v (fun _ => 0),?_,fun i => e.injective.extend_apply _ _ i⟩
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [e.injective.extend_apply]
    exact hv _
  · rw [Function.extend_apply' _ _ _ hj]
    simp

theorem rows (hex : ExactDilation c) (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hann : ∀ x : H, p^e • x = 0) (hlarge : initialLimit n c < p)
    (q : H → V) (hq : cnt (Cube.delta q) ≤ 2^n) :
    ∃ P : Read (rank n c) V, ∀ x, Row P (row q) (allRange n c) x := by
  rw [initialLimit,max_lt_iff,max_lt_iff,max_lt_iff] at hlarge
  obtain ⟨⟨hl,hrow⟩,hdet,hint⟩ := hlarge
  obtain ⟨k,hk,P,S,hS,h⟩ := large_rows hex hn q hq (dilationBits n c)
  let P' := P.comp (LinearMap.funLeft ℚ ℚ (Fin.castLEEmb hk))
  refine ⟨P',?_⟩
  apply extend_rows hp hann hrow hS P' _ (col_defect_mem q) (row_card _ hq) (by positivity)
    (L := goodRange n c)
  intro x hx
  have hdef : (defects (row q x)).card ≤ 2^n := by
    apply le_trans _ (row_card _ hq)
    apply card_le_card
    intro y hy
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hy
    exact row_defect_mem _ _ _ _
  obtain ⟨z,A,χ,t,hz,hr,ht,hf⟩ := row_lift hn hp hl hann _ hdef
  obtain ⟨v,u,hv,hu,he⟩ := h _ hx
  choose w hw hw' using fun y => pad hk (v y) (hv y)
  have hwe (y) : P' (rat (w y)) = P (rat (v y)) := by
    apply congrArg P
    funext i
    exact congrArg (fun a : ℤ => (a:ℚ)) (hw' y i)
  have hc : 0 < rowCells (liftTags n) (cubeTags n c) := by
    unfold rowCells liftTags cubeTags
    positivity
  exact good_row hp hann (cells_eq n c).le hc hdet hint (row q x) z A χ P' w t u hz hr hw
    ht hu hf (fun y => by rw [hwe]; exact he y)

def biRange (n c : ℕ) := bRange (rank n c) (2^n) (allRange n c)
def bothRange (n c : ℕ) := sRange (rank n c) (biRange n c)
def globalRange (n c : ℕ) := wholeRange (2^n) (bothRange n c) (rank n c)
def rowLimit (n c : ℕ) :=
  max (initialLimit n c) (max (bTest (2^n) (allRange n c)) (sTest (biRange n c)))

theorem uniform_rows (hex : ExactDilation c) (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hann : ∀ x : H, p^e • x = 0) (hlarge : rowLimit n c < p)
    (q : H → V) (hq : cnt (Cube.delta q) ≤ 2^n) :
    ∃ (P : Read (rank n c) V) (γ : Bil H (rank n c)),
      cnt (fun t : H × H => Err (row q) P γ t.1 t.2) ≤ globalRange n c := by
  rw [rowLimit,max_lt_iff,max_lt_iff] at hlarge
  obtain ⟨P,h⟩ := rows hex hn hp hann hlarge.1 q hq
  obtain ⟨P',β,hβ⟩ := bilinear hp hann hlarge.2.1 _ P (col_defect_mem q) (row_card q hq) h
  have hl : 0 < biRange n c := by
    have h := hβ 0
    exact (card_pos.mpr ⟨_,Cube.value_mem _ 0⟩).trans_le h
  obtain ⟨P'',γ,hs,hγ⟩ := symmetry hp hann hl hlarge.2.2 _ (row_sym q) P' β hβ
  exact ⟨P'',γ,total_range _ (row_sym q) (row_defect_mem q) (row_card q hq) P'' γ hs hγ⟩

#print axioms rows
#print axioms uniform_rows

end Cyclic.Network.Dilation
end
