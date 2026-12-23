import OrdersLowerExactFourSecant
import OrdersLowerExactFourBias
import OrdersGramPairExactFour
import OrdersWeylGrid
import OrdersFibreExactFour

/-! Prune both projections just once. Each one-axis test uses the
original set of completions. All local parameters except the width
of the first slot have been fixed before the accuracy is requested. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Finset Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r n : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {Z : ZMod p → Vec m} {T : Tri m} {s₁ s₂ : ZMod p}
  {f : ZMod p → ℝ} {E : ZMod p × ZMod p → Prop}

def trim (n : ℕ) (E : ZMod p × ZMod p → Prop) (h : ZMod p × ZMod p) :=
  E h ∧ good n (fun z => E z.swap) h.1 ∧ good n E h.2

lemma trim_mass (hh : eps n ≤ pr E) : eps (n+1) ≤ pr (trim n E) := by
  have hb (P : ZMod p × ZMod p → Prop) :
      pr (fun z => P z ∧ ¬good n P z.2) ≤ eps (n+2) := by
    rw [Cube.pr_pair_rev (fun x y => P (x,y) ∧ ¬good n P y)]
    apply Law.avg_of_le
    intro y _
    by_cases h : good n P y
    · simpa [h,Cube.pr_num,Counting.num] using (eps_pos (n+2)).le
    exact (Cube.pr_mono fun _ hx => hx.1).trans (le_of_not_ge h)
  have hb' : pr (fun z => E z ∧ ¬good n (fun a => E a.swap) z.1) ≤ eps (n+2) := by
    rw [← Completion.iso (Equiv.prodComm _ _)]
    exact hb (fun a => E a.swap)
  have hu : pr (fun z => E z ∧ ¬(good n (fun a => E a.swap) z.1 ∧ good n E z.2)) ≤
      eps (n+2) + eps (n+2) := by
    apply le_trans _ (add_le_add hb' (hb E))
    apply le_trans _ (Cube.union_bound _ _)
    apply Cube.pr_mono
    intro z hz
    rcases not_and_or.mp hz.2 with ha|ha
    · exact Or.inl ⟨hz.1,ha⟩
    exact Or.inr ⟨hz.1,ha⟩
  refine le_trans ?_ (Cube.pr_subtract hh hu)
  rw [Return.eps_add,Return.eps_add n 2]
  norm_num [eps]
  linarith

omit [NeZero p] in
lemma joined {y : ZMod p} {R : ℝ} (ha : Bohr γ R y) (hb : Bohr χ R y) :
    Bohr (Fin.append γ χ) R y := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using ha i
  | right i => simpa only [Fin.append_right] using hb i

def kernelBits (n : ℕ) := 8*biasBits n+5
def denBits (n : ℕ) := 2*(8*biasBits n)+4
def width (n : ℕ) := 25*kernelBits n+denBits n

lemma list_bound (hm : m ≤ n) (hr : r ≤ n^2) : m+r ≤ 2^kernelBits n := by
  have he : n ≤ 2^n := Nat.lt_two_pow_self.le
  have h₁ : m ≤ 2^(n*2) :=
    (hm.trans he).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : r ≤ 2^(n*2) := by rw [pow_mul]; exact hr.trans (Nat.pow_le_pow_left he _)
  apply (Nat.add_le_add h₁ h₂).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold kernelBits biasBits;omega)

theorem line_test (hh : Packet n f γ χ Z T s₁ s₂ E) (hf : Glue.unit f)
    (hr : r ≤ n^2) {u : ZMod p} (hu : good n E u) (z : ℕ) :
    Trial γ χ T (2^denBits n) (eps (width n+z)) (eps (width n)) (eps z) (edge Z s₂ u) := by
  have hw := ProductKernel.good_kernel (by unfold kernelBits;omega : 2 ≤ kernelBits n)
    (list_bound hh.lifts.size hr) (Fin.append γ χ)
  obtain ⟨b,w',hb,hc,hbias⟩ := local_bias hh hf hw (by unfold kernelBits biasBits;omega) hu
  obtain ⟨c,d,hu,hv,hGram⟩ := GramPair.weyl u (slice T (edge Z s₂ u))
    (j := biasBits n) (by unfold biasBits;omega) (by unfold kernelBits;omega)
    hw hf hb hc hbias
  intro l x hl hx
  obtain ⟨a,ha,ha',rfl⟩ := hl
  obtain ⟨s,hs,hs',rfl⟩ := hx
  exact WeylGrid.approx hw (a := 8*biasBits n) le_rfl
    (by unfold kernelBits;omega) _ c d hu hv hGram z (joined ha ha') (joined hs hs')

#print axioms line_test
end Cyclic.Orders.NearFour.Exact.HallProof
end
